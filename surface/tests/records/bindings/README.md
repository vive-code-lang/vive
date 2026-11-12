# Irrefutable copyable record bindings

Root selects `(left,ready) := expression;` and singleton `(only,) := expression;`
with optional multi-field trailing commas. The [contract](CONTRACT.md), Sources
and [expected cases](CASES.json) are frozen before implementation. RHS evaluates
once before publishing new bindings; declaration order and exact scalar/child
nominal snapshot types are preserved. Repeated `_` discards still evaluate guards.

Seven positives/fourteen refusals and fifteen explicitly reused value/trap rows
precede implementation. Root adopts the proposed codes, including S_SYNTAX for
excluded empty/grouped-single/bare/nominal/nested/typed/else pattern forms.
No field-shape inference, owning/outcome/host field or native ABI is added.

All execution is UNRUN at this freeze. Pure values/emitted text do not establish
RHS call counts. A separately proposed observable-effect actor requires its own
ordinary-syntax baseline and runtime check; it does not block this pure corpus.
No minimum2x token, speed/size or native theorem claim follows.
