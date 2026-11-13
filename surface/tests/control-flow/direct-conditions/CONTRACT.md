# Direct statement comparisons

For an ordinary checked scalar comparison used directly as an if/while
condition, emit the equivalent Core comparison edge instead of materializing
Bool0/1, joining and testing that temporary. All six comparison operators retain
their exact polarity. Evaluate the left operand, then the right operand exactly
once, with all existing numeric/call/propagation/cleanup checks intact.

Only the checked binary comparison node is eligible. Ordinary Bool values,
short-circuit expressions, host/text comparisons and other expressions retain
their existing value path. Remove no arithmetic, domain, byte, owner or failure
guard. Preserve output publication, successful/error exits, zero-iteration loops,
partial writes and the first failure. Public APIs and Core ABI do not change.

Freeze Source and literal behavior before implementation. Compare full real
Source/Core/Reference/native outcomes at O0/O3 over both call modes. Retain the
old emitted graphs as a code-shape control, not a new numerical oracle. Check
real fallible loop prefixes and effectful operands. This addresses one trip
recognition obstruction in #386, not affine stream discovery, successful-lap
proofs or a promised bulk-copy/runtime/token win.
