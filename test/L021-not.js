// L021-not: negation holds when the inner literal is undefined or false, and only then.

import assert from 'node:assert';
import { rego } from '../src/index.js';

const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const p = (body) => [`package t\np if {\n${body}\n}`];

assert.match(run(p('not true = false'), 'data.t.p = x'), /"x":true/);
assert.equal(run(p('not true = true'), 'data.t.p = x'), '[]');
assert.match(run(p('not false'), 'data.t.p = x'), /"x":true/);
assert.equal(run(p('not 0'), 'data.t.p = x'), '[]');
assert.match(run(p('not data.q'), 'data.t.p = x'), /"x":true/);
assert.match(run(p('y := "v0"\nnot data.q[y]'), 'data.t.p = x', { data: '{"q":{"v1":1}}' }), /"x":true/);
assert.equal(run(p('y := "v1"\nnot data.q[y]'), 'data.t.p = x', { data: '{"q":{"v1":1}}' }), '[]');
// A variable bound after the negated literal is read with that binding (OPA reorders the body).
assert.match(run(['package t\np := a if {\nnot a = 1\na = 2\n}'], 'data.t.p = x'), /"x":2/);
// A variable bound nowhere is still unsafe.
assert.throws(() => run(p('not x = 1'), 'data.t.p'), /var x is unsafe/);
// Negated body forms (future.keywords.not enables them).
const nb = (body) => [`package t\nimport future.keywords.not\np if {\n${body}\n}`];
assert.match(run(nb('not {\ninput.a\ninput.b\n}'), 'data.t.p = x', { input: '{"a":true}' }), /"x":true/);
assert.equal(run(['package t\nimport future.keywords\np if { not (input.a or input.b) }'], 'data.t.p = x', { input: '{"a":true}' }), '[]');
// Enumeration and iteration inside a negated body bind locally and are existential.
assert.equal(run(nb('not { l = ["a", "b"]; x = l[_]; x == "b" }'), 'data.t.p = x'), '[]');
assert.equal(run(nb('not { some x in ["a", "b"]; x == "b" }'), 'data.t.p = x'), '[]');
assert.equal(run(['package t\nimport future.keywords.or\nimport future.keywords.not\np if { not { some n in input.xs; n < 0 or n > 100 } }'], 'data.t.p = x', { input: '{"xs":[0,5,200]}' }), '[]');
assert.equal(run(['package t\nimport future.keywords.and\nimport future.keywords.not\np if { not { some n in input.xs; n > 0 and n < 10 } }'], 'data.t.p = x', { input: '{"xs":[-1,0,5]}' }), '[]');
// A declaration inside the body shadows the outer variable.
assert.match(run(nb('a = 2\nnot { a := 1; a == 3 }\na == 2'), 'data.t.p = x'), /"x":true/);

// `{` after not may open a set/object/comprehension term, not a body.
assert.equal(run(nb('not {1, 2}'), 'data.t.p = x'), '[]');
assert.equal(run(nb('not {}'), 'data.t.p = x'), '[]');
assert.equal(run(nb('not {"a": 1}'), 'data.t.p = x'), '[]');
assert.equal(run(nb('not {x | x := 1}'), 'data.t.p = x'), '[]');
// Redeclaring inside the body is still a compile error.
assert.throws(() => run(nb('not { x := 1; some x }'), 'data.t.p'), /assigned above/);

console.log('L021-not ok');
