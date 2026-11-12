# Independent checked division inputs

The complete input freeze precedes compiler implementation and execution. The
28 arithmetic decisions and six separate host/capture decisions are literal
manual answers. Large integer data use the existing exact Surface JSON wire;
Core/native harnesses decode those strings to exact integers. This slice changes
neither that wire nor the existing raw Core observation protocol.

The central discriminator is the domain Positive2..U. Dynamic2%3 must return2
although its unused quotient is0, and8/2 returns4 although its unused remainder
is0. Conversely2/3 and8%2 trap because their selected result is below2. Separate
constant-only Source controls preserve this same selected-result rule. Division
must not be synthesized using Source quotient/product/subtraction, and neither
physical scratch word is a new Source value simply because divmod produced it.

For exact wide arithmetic, U/2 = 9223372036854775807 and U%2 =1. The other
large pair follows 2^63 = 3*3074457345618258602+2. The odd2^53+1 pair preserves
the least significant bit across the existing decimal-string transport. Existing
addition overflow still traps before a following division; no later operator
rescues an invalid intermediate.

Both-constant zero rejects S_CONSTANT. A nonconstant left operand divided or
reduced by literal0 is admitted and traps at runtime after evaluation. This is
an explicit existing-style constant policy, not a purity, path-refinement or
recoverable-error rule. Branch and short-circuit rows skip invalid division.
Bool, distinct numeric nominals and unanchored local types keep their contracts.

`direct-core.vive` is handwritten and independent of generated Surface Core.
Each operation uses two distinct fresh divmod destinations and guards only the
selected result. Dynamic/literal-zero failures publish no result. Actual Core
admission and Reference execution must run before the candidate integration.

The six host rows use the existing original Store/Row/Twin objects. `host.vive`
keeps both numeric reads INLINE as binary operands: the full-freeze refinement
from the first Source-only commit removes prebound scalar locals so callback
traces exercise the new operators' left-to-right, once-only evaluation. The
manual Core/value/trace decisions are unchanged by that refinement. Saved Row
capture occurs first; left failure skips right, right failure follows a valid
left, and divisor/selected-result failure settles the retained capture. Lawful
field callbacks can be effectful. These traces count authored callbacks, not
physical memory loads or descriptor clears. Core typing/source/maps carry the
cleanup obligation; invalid backing/native callback exceptions are excluded.

Root owns the explicit promotion of the original n/2 Source refusal and preserves
its earlier Unsupported forecast. Existing Sources without these operators,
full-word guards/exact wire, count/adapter/storage limits and host/resource
permissions remain compatibility controls. Qualification is pending both emitters
and native O0/O3. No general-language completion, native theorem, deployment,
performance, or minimum whole-agent token result follows from this finite gate.
