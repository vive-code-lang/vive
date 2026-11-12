# Checked nonnegative shifts

Next selected numeric slice after bitwise72fe6c7a2. This is a frozen intended
contract, not implemented syntax or new runtime evidence. Existing Core shl/shr
mask counts modulo64; Surface MUST guard rather than inherit that policy. No
Core source/ABI/wire/default/count-capacity change is selected.

## Data, count and result

Admit binary << and >>. Data uses the ordinary resolved nonnegative nominal
numeric domain; the result retains that domain. Runtime count expressions use
their own independently determined numeric domain and need not match the data.
Neither operand may be Bool, view, record or another nonnumeric value. Validate
count obligations after ordinary call constraints settle, so private parameters
may learn a count domain from typed callers. Do not infer a numeric default.

A direct integer RHS, including parenthesized literals, has an internal count
role rather than a Source nominal type. Preserve its exact unsigned value0..U.
This role is not stored, passed, returned or exposed as a new public type.
Values beyond U retain the existing S_UNSUPPORTED transport boundary. A literal
count need not fit the data domain: Positive2..17 may shift by literal0.

Initially n<<(1+2) has no count-domain anchor and refuses S_INFERENCE; use an
explicit Count(1+2), an expression anchored by a typed count, or a direct literal.
Do not pre-fold arbitrary untyped arithmetic or remove its intermediate checks.
An unannotated private count supplied only untyped literals remains unresolved;
typed callers or an explicit count parameter annotation are required.

## Evaluation and checked outcomes

Evaluate data then count exactly once. Preserve all operand effects, arithmetic
guards and failures. After evaluating both, a count>=64 traps, even for data0.
For admitted counts0..63, right shift is unsigned floor(data/2^count). Left shift
MUST first establish data <= (U >> count), then compute the shift. Lost high bits
trap before the ordinary selected-result domain guard; do not wrap or mask them.
The threshold is physical scratch, not a value of the Source data domain.

Data operation constants keep their actual values, including literals outside
the contextual nominal interval. Any omitted loss guard must cover actual
constants as well as runtime domain values, preserving the #359 correction.
Both-constant operations follow the existing constant policy: invalid count,
lost bits or invalid selected result reject S_CONSTANT. Dynamic data with literal
64 remains admitted and traps after operand evaluation, like dynamic division
by literal zero. Intermediate failures remain observable in either direction.
Current trap/capture cleanup and output-publication rules remain required.

## Precedence and scope

Longest << and >> lexer tokens precede < and >. Strongest binary tiers become
* / %, then + -, then << >>, then &, then ^, then |, then comparisons/equality,
then logical &&/||. Shifts associate left. Prefix ! stays above all binary tiers;
old relative precedence and comparison-chain refusal remain unchanged. '..'
remains a contextual count/Bytes separator, not a new range-valued expression.
Complement, signed/arithmetic shifts, rotations, saturating/modular shifts,
generic count families and new machine-width Source types remain excluded.

## Independent gate

Freeze Source/manual answers and authored Core before implementation. Cover
counts0/1/63/64/U, transport loss, selected nonzero minima/nonpower maxima,
distinct count/data domains, actual out-of-context data constants, constant
refusals and dynamic literal64 effects. Include ordered capture/provider
operands and traps; distinguish numeric-count failure from earlier operand
failures. Preserve Bool short circuiting, prefix binding and old no-shift Core/API
bytes. Use a modest original math/host cohort through actual Core then both
Surface lowerers/nativeO0/O3. Keep Source-only controls and informed regressions
separate; batch optional archival at a stable checkpoint. No native theorem,
performance/deployment or whole-agent minimum2x claim follows.
