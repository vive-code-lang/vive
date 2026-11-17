# Closed scalar auxiliary parameter proposal

This is a prospective independent packet, not admitted behavior. Private numeric
templates retain one NumericDomain binder and result exactly T. Every parameter
is explicitly T or an explicitly closed scalar type, with value access. Closed
Bool/domain contracts remain distinct from T and keep exact nominal checks.
No record/outcome/owner/host/view, public generic signature, extra binder,
implicit conversion or effect authority is granted. Existing result-only and
zero-argument policies remain unchanged. An instance key remains declaration/T:
closed auxiliary contracts do not vary between callers.

The candidate and manual concrete control have four identical public entries.
Eight literal histories cover true/false Count and Byte selection, bounded
Count-to-Byte conversion/addition, dynamic overflow and private signature
inference. `inferred(flag)->Byte` must infer flag as Bool through a closed
parameter, while literal arguments and result determine T=Byte. Unmarked
helpers stay monomorphic. The existing all-T packet is unchanged.

Before implementation, candidate admission should refuse at the initial all-T
shape gate; the ordinary concrete control should admit. After implementation,
all bodies and every requested instance must check with ordinary guards. Refuse
nominally wrong closed Count arguments, inconsistent T arguments, non-scalar
closed parameters and public generic boundaries. Freeze exact refusal fixtures
before running them. Existing TypeEnv and ordinary call rules determine names,
scopes and visibility; do not synthesize unconstrained fake domains.

No target, Source/API/Core/Reference/native result, performance, binary size,
whole-agent ratio, new syntax or theorem is claimed by this proposal. A later
receiver may use actual arity-one/two scalar exports, both call modes and O0/O2.

An unused ordinary inferred_unused(flag)->Byte helper appears in both treatments.
Its closed condition slot must infer Bool without any typed caller. Four separately
authored negative fixtures freeze nominal mismatch, inconsistent T, non-scalar
Result and unknown closed nominal diagnostics before execution.
