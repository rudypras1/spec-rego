# L021-not

Negation: `not expr` holds exactly when `expr` does not — it is undefined, or every value it takes is
`false`. Bindings made inside the negated literal never escape, and an error raised inside stands.

Also parsed here: `not { body }` and `not (a and b)` / `not (a or b)`, negating a whole body.

A variable a negated literal reads may be bound by a literal written after it, as OPA's safety check
reorders the body (`not a = f(1); a = f(2)`). The core's check refuses that order in the modules stage, so
this leaf reviews the refusal and moves each negated literal after the literals that bind its variables.
A variable bound nowhere remains `rego_unsafe_var_error`.
