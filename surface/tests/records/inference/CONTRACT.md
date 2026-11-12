# Proposed exact private record input inference

This proposal removes annotations from private **copyable record input** formals,
not result contracts or boundaries. `echo(value)->Pair` may infer value:Pair from
ordinary exact nominal constraints. Calls, explicitly typed locals and explicit
helper return contracts may supply facts through the existing bounded fixed point.
The inferred type must be one complete canonical private record nominal.

There is no field-name duck typing, structural coercion, overload search or
selection of a convenient record shape. `value.left` alone cannot choose Pair
rather than an equal-shaped Twin. An unused ambiguous formal refuses S_INFERENCE.
Conflicting Pair/Twin callers refuse S_TYPE in either function declaration order.
Public inputs/Core prototypes remain explicitly typed; owner/loan/host inference
is not expanded. Helper results remain explicit throughout this packet.

The first three explicit/inferred pairs reuse the existing scalar, nested and
module record Sources. Only private parameter annotations are removed. Their
scalar APIs, copy/wholeassignment/helper snapshots, guards and runtime values
remain unchanged. A small informed anchor Source separately tests unused formals
resolved by declared record return or typed local, plus a call-anchored reader;
all reuse the prior scalar value rather than introduce a numeric oracle.

Bounded agent context must report resolved Pair/Bundle/Leaf inputs and ordered
record/domain dependencies, including alpha.Pair in the module case. It must not
serialize unresolved variables or infer a record from projection spelling. Existing
source/type/dependency/slot budgets remain; no new inference search framework.

Proposed codes follow existing independent outcome-inference controls:
S_INFERENCE ambiguous unused input; S_TYPE exact nominal conflict; S_SIGNATURE
public or bodyless Core-prototype unannotated input; S_RESOURCE owner-mode input.
Boundary literals are reused unchanged from inference/outcomes/cases.json, so
this feature cannot silently relax their historical rules. Root must adopt the
new record contract/codes before a harness or implementation is written.

All behavior rows explicitly reuse previous source-reasoned values, including
traps/sentinels where selected. No values are obtained from compiler output. No
compiler implementation read or compiler/test/build execution, shared writes or
commits occurred. This is annotation reduction with unchanged ABI/defaults, not
a measured token-efficiency, performance or native-proof result.
