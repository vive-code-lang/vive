# Observe a record producer's effects

[The producer](tick.vive) pushes onto a vector and returns a pair.
[Projection](baseline.vive) and [unpacking](bindings.vive) each call it once.
The [duplicate control](duplicate-rhs.vive) calls it twice. On inputs
`7, true`, draining the vector adds one or two to the saved value,
so the three outputs are 8, 8 and 9.

[Run both record checks](../README.md). They use the [saved outcomes](CASES.json)
for the output place and Reference heap, including one allocation
attempt and no retained allocation. The [matching examples](../../patterns/actor/README.md)
use the same producer inside a stored result.
