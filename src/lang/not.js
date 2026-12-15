// L021-not: Negation: `not expr`, undefined as true (DESIGN.md "Evaluation" and "Leaves").
//
// A negated literal holds exactly when the literal inside it does not: the inner expression is undefined, or
// every value it takes is false. Bindings the inner literal makes never escape. An error the inner literal
// raises stands (a builtin error in non-strict mode is already undefined by the time it reaches here).
// `not { body }`, and `not (a and b)` / `not (a or b)` where the module enables those words, negate a body.
//
// OPA's safety check reorders a body so a variable a negated literal reads may be bound by a literal written
// after it (`not a = f(1); a = f(2)`). The core's check runs in the modules stage and refuses that order, so
// this leaf reviews that refusal: when moving each negated literal after the literals that bind its variables
// makes the body safe, it reorders the body and lets compilation go on.

import { onStageError } from '../core/compile.js';
import { evalBody, evalLiteral, intercept } from '../core/eval.js';
import { defineNode, defineSyntax, syntaxOf } from '../core/registry.js';

function* evalInner(literal, env) {
  if (literal.body !== undefined) {
    yield* evalBody(literal.body, env);
  } else if (literal.kind === 'Or') {
    yield* evalBody(literal.left, env);
    yield* evalBody(literal.right, env);
  } else if (literal.kind === 'And') {
    yield* evalBody([...literal.left, ...literal.right], env);
  } else {
    yield* evalLiteral({ ...literal, negated: false }, env);
  }
}

function* evalNot(literal, env) {
  const it = evalInner(literal, env)[Symbol.iterator]();
  const any = !it.next().done;
  it.return?.();
  if (!any) yield env;
}

defineNode('Not', evalNot);
intercept('literal', 'Not', evalNot);


// A declaration inside a negated explicit body (`a := 1`, `some a`, `some a in xs`) shadows an outer `a`:
// OPA scopes it to the body. The logic leaf renames such declarations, but only after the compile stages,
// and the declarations stage refuses the shadowed name first (`var a referenced above` when the outer body
// already read it). Rename the declared names here, at parse, so every stage sees the body's own variables;
// references before the declaration still read the outer variable, as OPA's do.
let freshCount = 0;

function renameVars(node, active) {
  if (node === null || typeof node !== 'object') return;
  if (Array.isArray(node)) { node.forEach((item) => renameVars(item, active)); return; }
  if (node.kind === 'Var' && active.has(node.name)) { node.name = active.get(node.name); return; }
  if (node.kind === 'And' || node.kind === 'Or') { renameBodyDecls(node, active); return; }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'body') renameVars(value, active);
  }
}

function declaredVars(term, out = []) {
  if (term === null || typeof term !== 'object') return out;
  if (term.kind === 'Var') out.push(term);
  else if (Array.isArray(term)) term.forEach((item) => declaredVars(item, out));
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') term.items.forEach((i) => declaredVars(i, out));
  else if (term.kind === 'ObjectTerm') term.entries.forEach(([k, v]) => { declaredVars(k, out); declaredVars(v, out); });
  return out;
}

function renameBodyDecls(node, inherited = new Map()) {
  for (const side of ['left', 'right']) {
    const body = node[side];
    if (!Array.isArray(body)) continue;
    const explicit = side === 'left' ? node.explicitLeft !== false : node.explicitRight !== false;
    if (!explicit) { body.forEach((lit) => renameVars(lit, inherited)); continue; }
    const active = new Map(inherited);
    const declare = (v) => {
      if (!active.has(v.name)) active.set(v.name, `__l021_${freshCount++}__`);
      v.name = active.get(v.name);
    };
    for (const lit of body) {
      if (lit.kind === 'Some') { lit.vars.forEach(declare); continue; }
      if (lit.kind === 'SomeIn') {
        renameVars(lit.domain, active);
        if (lit.key) declaredVars(lit.key).forEach(declare);
        declaredVars(lit.value).forEach(declare);
        continue;
      }
      const term = lit.kind === 'Expr' ? lit.term : null;
      if (term?.kind === 'Call' && term.infix === ':='
        && term.args.length === 2) {
        renameVars(term.args[1], active);
        declaredVars(term.args[0]).forEach(declare);
        continue;
      }
      renameVars(lit, active);
    }
  }
}

// `not { body }` and `not (…)` are the logic leaf's forms: its parser builds the operand bodies the compile
// stages walk (renaming, safety, local assignment), and its evaluator negates them. Hand those two forms to
// the `logic` table's `not` entry when it is registered; reading the body here instead would leave its
// literals unrenamed, so enumeration, iteration and `:=` inside the body would not evaluate as OPA's do.
// A plain `not expr` is this leaf's: the inner literal, negated, with `and`/`or` not read into it.
function parseNot(p, start) {
  if (p.at('{') || p.at('(')) {
    const logicNot = syntaxOf('logic', 'not');
    if (logicNot !== undefined) { const node = logicNot(p, null, start); renameBodyDecls(node); return node; }
  }
  const saved = p.logic;
  p.logic = new Set();
  try {
    const inner = p.parseLiteral();
    return { ...inner, negated: true, text: p.text(start) };
  } finally {
    p.logic = saved;
  }
}

defineSyntax('literal', 'not', parseNot);

// Every variable name under `node`.
function varsOf(node, out = new Set()) {
  if (node === null || typeof node !== 'object') return out;
  if (node.kind === 'Var' && typeof node.name === 'string') out.add(node.name);
  for (const value of Object.values(node)) {
    if (Array.isArray(value)) for (const item of value) varsOf(item, out);
    else varsOf(value, out);
  }
  return out;
}

const isRoot = (name) => name === 'data' || name === 'input' || name.startsWith('$') || name === '_';

// Move each negated literal after every literal that is not negated, keeping the rest in order. Answers true
// when that leaves every variable a negated literal reads bound outside it (by the head, or by a literal of
// the body), and no variable of the body is left bound nowhere.
function reorderBody(body, headVars) {
  const negated = body.filter((lit) => lit.negated);
  if (negated.length === 0) return false;
  const rest = body.filter((lit) => !lit.negated);
  const bound = new Set(headVars);
  for (const lit of rest) for (const name of varsOf(lit)) bound.add(name);
  for (const lit of negated) {
    for (const name of varsOf(lit)) {
      if (!isRoot(name) && !bound.has(name)) return false;
    }
  }
  body.splice(0, body.length, ...rest, ...negated);
  return true;
}

function bodiesOf(program) {
  const bodies = [{ body: program.query, headVars: [] }];
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (let r = rule; r; r = r.else) {
        const headVars = [];
        for (const arg of r.args ?? []) for (const name of varsOf(arg)) headVars.push(name);
        bodies.push({ body: r.body, headVars });
      }
    }
  }
  return bodies;
}

onStageError((name, error, program) => {
  if (name !== 'modules' || error?.code !== 'rego_unsafe_var_error') return false;
  let moved = false;
  for (const { body, headVars } of bodiesOf(program)) {
    if (reorderBody(body, headVars)) moved = true;
  }
  return moved;
});
