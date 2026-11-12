# Full-word declared domains — selected numeric candidate

Implementation and independent qualification are pending. This is a bounded
extension of named nonnegative domains, not a new numeric default or modular
Source arithmetic. Preserve the existing narrow implementation as a control.

## Values and checked arithmetic

Admit declared domain endpoints and contextual operation literals through
U = 18446744073709551615. Keep nominal identity, explicit conversions, local and
monomorphic private inference; an unanchored integer does not choose a default.
Reject negative/reversed domains and values above U under existing diagnostic
categories. Bool remains distinct. Source +, -, * remain mathematical checked
operations, including every intermediate operation and lower/upper domain guard.
A later multiply by zero or narrowing cannot erase an earlier failure.

Evaluate each operand once, left-to-right, before using its fresh result.
For possible addition overflow, require left <= the physical sum before the
Source domain guard. For possible multiplication overflow, require the Core
high product to be zero before the result guard; Core already has mul/mulhi.
Keep subtraction's right <= left precondition. Neither low product nor wrapped
sum becomes a Source value on failure. Skip only these new transport-overflow
checks when declared operand upper bounds prove L+R<=U or L*R<=U; do not skip
operand evaluation, existing intermediate or target-domain checks. Existing
narrow-domain lowering must remain byte-identical where these conditions hold.
Constant evaluation remains exact and preserves intermediate range refusals.
No Core source/instruction, native ABI or source-review lock change is planned.

## Separate profile limits

Raise only the ordinary numeric declaration/literal ceiling. Keep current
count-loop domain, raw operation-adapter literal, collection/provider capacity,
allocation extent, byte/window and resource limits unchanged in this slice.
A full-word domain does not prove valid storage or permit a giant loop. Wide
count iteration needs a separate explicit admission/early-exit gate. Do not
blindly replace every former MAX_DOMAIN use or introduce a width-named type.

## Exact agent-tool JSON

JSON data must not silently lose large integer bits in JavaScript clients.
For public Surface JSON integer data, preserve numbers in the exact interoperable
range -(2^53-1)..(2^53-1); encode integers outside that range as canonical decimal
strings (no exponent, plus, leading zero or decimal point). Keep bool/null/text
unchanged. Existing small-value APIs and fingerprints remain byte-identical.
Apply this exact representation before computing API fingerprints, and consistently
to API/context/editor descriptions, run results and source-map input values.
Internal arithmetic and native ABI remain integer words; this is wire transport.

CLI --inputs keeps existing small JSON number/Bool behavior and rejects small
numeric strings as before. Large inputs outside the interoperable range MUST be
canonical unsigned decimal strings and <=U; bare large JSON numbers are refused
at this boundary rather than relying on a client's Number precision. The semantic
Emitter API may still accept exact Python integers; do not confuse that internal
entry with JSON. Reject fractional/noncanonical/out-of-range large strings without
coercing text, booleans or floats. Read decimal strings losslessly before checking
the declared nominal input domain. Do not add float arithmetic or a numeric default.

## Independent gate before publication

Freeze Source/manual answers and authored checked Core controls before code.
Cover u32 edges, 2^53±1, 2^63±1, U-1/U/U+1; carry and high-product overflow whose
low word looks valid; zero/one products; underflow/nonzero minima; helpers and
intermediate failures. Test unanchored inference, constant refusal, Bool, literal
and old adapter/count fences separately. Include exact API fingerprint/context/
editor/CLI JSON roundtrips with actual JavaScript JSON.parse/BigInt, including
small-API compatibility and malformed large input refusal.

Run actual Core/Reference/native for both lowerers and O0/O3, with portable
product fallback separately selected and confirmed. Retain output/activity
observations on traps and at least one existing captured/resource cleanup path.
Preserve first failures and independent expected values. Successful finite cases
establish no native theorem, signed/arbitrary integer support, new count/capacity
admission, full ordering parity, performance/size win or whole-agent minimum 2×.
