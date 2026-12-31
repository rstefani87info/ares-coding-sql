import {
  SqlDocument,
  resolveDialect,
  coarseKind,
  lineage,
  inferType,
  formatType,
  allQueryExprs,
  walkExprs,
} from "sqllens";

/** Dialetto usato quando `this_options.dialect` non è specificato. */
const DEFAULT_DIALECT = "mysql";

/**
 * Testo sorgente coperto da un nodo IR. I nodi di uno statement hanno span cella-relativi,
 * quindi `base` è l'offset di inizio della cella nel documento.
 *
 * @param {string} source
 * @param {number} base
 * @param {object} node
 * @returns {string|undefined}
 */
function spanText(source, base, node) {
  const start = node?.cst?.start?.start;
  const stop = node?.cst?.stop?.stop;
  return typeof start === "number" && typeof stop === "number" && stop >= start
    ? source.slice(base + start, base + stop + 1)
    : undefined;
}

/**
 * Riferimento compatto a una sorgente (tabella/vista, CTE, subquery, laterale, graph).
 *
 * @param {object} node
 * @returns {{ kind: string, name?: string, parts?: string[], fqn?: string, alias?: string }}
 */
function sourceRef(node) {
  switch (node?.kind) {
    case "table":
      return { kind: "table", name: node.relation.name, parts: [...node.relation.parts], fqn: node.relation.fqn, alias: node.alias };
    case "subquery":
      return { kind: "subquery", alias: node.alias };
    case "lateral":
      return { kind: "lateral", name: node.alias };
    case "graphtable":
      return { kind: "graphtable", name: node.graph?.join("."), alias: node.alias };
    default:
      return { kind: node?.kind ?? "unknown" };
  }
}

/**
 * Le espressioni proprie di un blocco SELECT (proiezioni, WHERE, ON, GROUP BY, HAVING, QUALIFY).
 *
 * @param {object} select
 * @returns {object[]}
 */
function selectExprList(select) {
  return [
    ...(select.projections ?? []).map((projection) => projection.expr),
    ...(select.where ? [select.where] : []),
    ...(select.joinConditions ?? []),
    ...(select.groupBy ?? []),
    ...(select.having ? [select.having] : []),
    ...(select.qualify ? [select.qualify] : []),
  ];
}

/**
 * Visita ogni blocco SELECT di un QueryExpr (ricorsivo su setop e pipe);
 * per i pipe viene creata una vista parziale con le sole parti rilevanti.
 *
 * @param {object} query
 * @param {(select: object) => void} visit
 */
function forEachSelect(query, visit) {
  const handlePipeStage = (stage) => {
    if (stage.op === "select" || stage.op === "extend" || stage.op === "window") {
      visit({ projections: stage.projections, from: [] });
    } else if (stage.op === "aggregate") {
      visit({ projections: stage.aggregates, from: [], groupBy: stage.groupBy, aggregated: true });
    } else if (stage.op === "join") {
      visit({ projections: [], from: [stage.source] });
    }
  };

  const walkBody = (body) => {
    if (!body) {return;}
    if (body.kind === "select") {
      visit(body);
    } else if (body.kind === "setop") {
      walkBody(body.left);
      walkBody(body.right);
    } else if (body.kind === "pipe") {
      walkBody(body.input);
      for (const stage of body.stages ?? []) {
        handlePipeStage(stage);
      }
    }
  };
  walkBody(query.body);
}

/**
 * Raccoglie le funzioni invocate sotto un'espressione, deduplicate per nome.
 *
 * @param {object} expr
 * @param {Map<string, object>} out
 * @param {string} source
 * @param {number} base
 */
function collectFunctions(expr, out, source, base) {
  for (const node of walkExprs(expr)) {
    if (node.kind !== "function") {continue;}
    const key = node.name.toLowerCase();
    const known = out.get(key);
    if (known) {
      known.count += 1;
      continue;
    }
    out.set(key, {
      name: node.name,
      aggregate: !!node.aggregate,
      window: !!node.window,
      distinct: !!node.distinct,
      args: node.args.length,
      count: 1,
      text: spanText(source, base, node),
    });
  }
}

/**
 * Nome → tipo delle proiezioni non-star del blocco radice.
 *
 * @param {object} ast
 * @param {object} scope
 * @param {object} schema
 * @returns {Map<string, string>}
 */
function outputTypeMap(ast, scope, schema) {
  const map = new Map();
  const body = ast.body;
  if (body?.kind !== "select") {return map;}
  for (const projection of body.projections) {
    if (projection.isStar) {continue;}
    const name = projection.name ?? (projection.expr.kind === "column" ? projection.expr.parts.at(-1) : undefined);
    if (!name) {continue;}
    const type = formatType(inferType(projection.expr, scope, schema));
    if (type !== "unknown") {map.set(name, type);}
  }
  return map;
}

/**
 * Colonne visualizzate dallo statement: nomi risolti (star espansi) + tipo + origini
 * quando è disponibile uno `schema`; altrimenti i soli nomi strutturali.
 *
 * @param {object} scopes ScopeTree dello statement
 * @param {object} ast
 * @param {object} [schema]
 * @returns {object[]|"unknown"}
 */
function buildColumns(scopes, ast, schema) {
  const scope = scopes.root;
  if (schema) {
    const types = outputTypeMap(ast, scope, schema);
    const columns = lineage(scopes, schema).all.map((entry) => {
      const column = { name: entry.output };
      const type = types.get(entry.output);
      if (type) {column.type = type;}
      if (entry.origins.length) {column.origins = entry.origins.map((origin) => ({ table: [...origin.table], column: origin.column }));}
      return column;
    });
    if (columns.length) {return columns;}
  }
  return scope.outputs === "unknown" ? "unknown" : scope.outputs.map((name) => ({ name }));
}

/**
 * Struttura puntuale di uno statement: colonne, tabelle/viste, relazioni, aggregazioni, funzioni.
 *
 * @param {object} input
 * @returns {object}
 */
function buildStructure({ ast, scopes, source, base, schema }) {
  const tables = new Map();
  const relations = [];
  const functions = new Map();
  const groupBy = [];
  const filters = [];
  let having;
  let aggregated = false;
  let hasQuery = false;

  const addTable = (ref) => {
    const key = `${ref.kind}:${ref.fqn ?? ref.name ?? ref.alias ?? ""}`;
    if (!tables.has(key)) {tables.set(key, ref);}
  };

  const handleSelectSources = (select) => {
    const sources = (select.from ?? []).map(sourceRef);
    for (const ref of sources) {addTable(ref);}
    return sources;
  };

  const handleSelectAggregations = (select) => {
    if (select.aggregated) {aggregated = true;}
    if (select.where) {filters.push(spanText(source, base, select.where));}
    if (select.having && having === undefined) {having = spanText(source, base, select.having);}
    for (const expr of select.groupBy ?? []) {groupBy.push(spanText(source, base, expr));}
  };

  const handleSelectJoins = (select, sources) => {
    for (const join of select.joins ?? []) {
      const index = (select.from ?? []).indexOf(join.source);
      relations.push({
        kind: join.kind,
        left: index > 0 ? sources[index - 1] : undefined,
        right: sourceRef(join.source),
        ...(join.using ? { using: [...join.using] } : {}),
        ...(join.on ? { on: spanText(source, base, join.on) } : {}),
      });
    }
  };

  for (const query of allQueryExprs(ast)) {
    for (const cte of query.ctes ?? []) {addTable({ kind: "cte", name: cte.name });}

    forEachSelect(query, (select) => {
      if (select.unsupported?.includes("non-query")) {return;}
      hasQuery = true;

      const sources = handleSelectSources(select);
      handleSelectAggregations(select);
      handleSelectJoins(select, sources);

      for (const expr of selectExprList(select)) {collectFunctions(expr, functions, source, base);}
    });

    const trailing = [
      ...(query.orderBy ?? []),
      ...Object.values(query.limit ?? {}).filter((value) => typeof value === "object"),
    ];
    for (const expr of trailing) {collectFunctions(expr, functions, source, base);}
  }

  return {
    columns: hasQuery ? buildColumns(scopes, ast, schema) : [],
    tables: [...tables.values()],
    relations,
    aggregations: { aggregated, groupBy, having },
    filters: filters.filter(Boolean),
    functions: [...functions.values()],
  };
}

/**
 * Analizza una stringa contenente uno o più comandi SQL.
 *
 * Suddivide il sorgente nei singoli statement (separatore top-level `;` o `GO`),
 * li analizza con sqllens e restituisce, per ciascuno, categoria, IR, struttura
 * (colonne/tabelle/relazioni/aggregazioni/funzioni) e diagnostiche.
 * Con uno `schema` restituisce anche i livelli semantici (qualify/tipi/simboli).
 *
 * @param {string} this_sql Sorgente SQL (uno o più comandi).
 * @param {object} [this_options]
 * @param {string} [this_options.dialect="mysql"] Nome dialetto o motore (es. "postgres", "mariadb", "sqlserver").
 * @param {object} [this_options.schema] SchemaProvider per il livello semantico.
 * @param {string} [this_options.uri] URI del documento.
 * @param {number} [this_options.version=0] Versione del documento.
 * @returns {{
 *   dialect: string,
 *   source: string,
 *   errors: number,
 *   diagnostics: object[],
 *   commands: {
 *     index: number,
 *     text: string,
 *     category: string,
 *     kind: string,
 *     start: number,
 *     end: number,
 *     separator: (object|undefined),
 *     errors: number,
 *     diagnostics: object[],
 *     ast: object,
 *     scopes: object,
 *     structure: {
 *       columns: ({ name: string, type?: string, origins?: { table: string[], column: string }[] }[]|"unknown"),
 *       tables: { kind: string, name?: string, parts?: string[], fqn?: string, alias?: string }[],
 *       relations: { kind: string, left?: object, right: object, using?: string[], on?: string }[],
 *       aggregations: { aggregated: boolean, groupBy: string[], having?: string },
 *       filters: string[],
 *       functions: { name: string, aggregate: boolean, window: boolean, distinct: boolean, args: number, count: number, text?: string }[]
 *     }
 *   }[],
 *   semantic: (object|undefined)
 * }}
 *
 * @prototype {string}
 */
export default function analyzeSql(this_sql, this_options = {}) {
  const source = String(this_sql ?? "");
  const requested = this_options.dialect ?? DEFAULT_DIALECT;
  const dialect = resolveDialect(requested);

  if (!dialect) {
    throw new Error("unknownDialect");
  }

  const schema = this_options.schema;
  const document = SqlDocument.create(source, dialect, {
    uri: this_options.uri,
    version: this_options.version ?? 0,
  });
  const semantic = schema ? document.analyze(schema) : undefined;

  return {
    dialect,
    source,
    errors: document.errors,
    diagnostics: [...document.diagnostics],
    commands: document.statements.map((cell, index) => {
      const { span } = cell;
      const stop = span.separator ? span.separator.start : span.end;
      return {
        index,
        text: source.slice(span.start, stop).trim(),
        category: cell.category,
        kind: coarseKind(cell.category),
        start: span.start,
        end: span.end,
        separator: span.separator,
        errors: cell.errors,
        diagnostics: [...cell.diagnostics],
        ast: cell.ast,
        scopes: cell.scopes,
        structure: buildStructure({ ast: cell.ast, scopes: cell.scopes, source, base: span.start, schema }),
      };
    }),
    semantic,
  };
}
