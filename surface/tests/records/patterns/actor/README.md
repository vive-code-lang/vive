# Observe effects while matching a result

[Scoring inside the arm](match.vive) and [saving the payload](pattern.vive)
each call the [vector producer](../../bindings/actor/README.md) once.
The [duplicate control](duplicate-rhs.vive) calls it twice.
All three use `using` to release the vector when the function exits.

[Run both record checks](../../bindings/README.md). These
[three outcomes](CASES.json) reuse the binding experiment's values
and Reference heap expectations. They exercise successful pushes
and the `Ok` arm only.
