# Checked nonnegative division and remainder

Selected follow-up to full-word numerics; implementation and new qualification
are pending. Use the existing `/` and `%` grammar at multiplicative precedence.
This adds no numeric default, float/signed interpretation, new Core instruction,
ABI, JSON format or count/storage permission.

## Source meaning and evaluation

Operands retain ordinary nominal numeric unification and inference. Bool, views
and mismatched domains remain errors. Evaluate left then right exactly once,
preserving each operand's existing guards/effects. With b>0, a/b is floor(a/b)
and a%b is the remainder r, with a=q*b+r and 0<=r<b. Only the selected Source
result receives its declared lower/upper domain check. Zero divisor traps after
operand evaluation; it is not a recoverable Result error or a wrapping value.
Existing short-circuit/branch behavior and intermediate failures remain visible.

Constant policy follows existing arithmetic: when BOTH operands are compile-time
constants, fold exact quotient/remainder and reject zero with S_CONSTANT before
attempting host arithmetic. Preserve constant intermediate-domain refusals even
when a later expression cancels the value. A nonconstant left operand with a
known zero divisor remains admitted under ordinary operand rules and traps at
runtime after evaluation; add no new purity/path-refinement rule. Independently
stored/passed values still require their existing domain contracts.

## Selected result versus internal scratch

Lower through existing Core divmod with two distinct fresh word destinations.
For division, guard/publish quotient only; for remainder, guard/publish remainder
only. The unused physical result is not a value of the Source domain. In a domain
2..U, dynamic 2%3=2 and8/2=4 succeed, although the unused quotient/remainder is0.
Dynamic2/3 and8%2 fail that domain's lower bound. Do not implement remainder as
Source a-(a/b)*b: that would add an invalid quotient guard/repeated evaluation.

Core zero refusal takes the current Source trap. Current expression-local
handles settle before enclosing capture/owner cleanup as already required.
Neither quotient nor remainder is published on refusal or selected-domain failure.
Typed get/division scratch stays vacant until the corresponding success path.
No new cleanup/host authority or native-refinement theorem is implied.

## Independent gate

Freeze Sources, manual values and authored Core controls before code. Cover zero,
U/1,U%1,U/U,U%U,U/2,U%2, divisor>a, ordinary truncation and both nonzero-minimum
selected/unused cases. Cover dynamic and fully constant zero, Bool, inference,
nominal mismatch, intermediate overflow before division and skipped branches.
Existing +,-,* and exact JSON/API/Core bytes stay unchanged where no new operator
is used. Preserve old division-refusal forecasts with explicit adoption rather
than silently rewriting their fixtures.

Use actual Core/Reference/native O0/O3 and both Source lowering strategies. Include
operand-order/once controls on original host data, left failure skipping right,
right failure after left, and at least one retained capture on zero/result-domain
trap. Review actual output activity per ABI; do not invent a uniform sentinel or
native handle-clear counter. Preserve first failures, independent expected values
and unmodified count/adapter/capacity/resource limits. Finite success is not full
language completion, performance/deployment parity or the minimum whole-agent2×.
