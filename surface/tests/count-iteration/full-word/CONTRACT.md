# Full-word checked count iteration

Lift only the normal count-loop domain maximum from 2^32-1 to the already
admitted numeric transport maximum 2^64-1. Keep exact nominal identity, a zero
lower bound, deferred inference, immutable index Binding, fresh captured bound,
once-only endpoint evaluation, source/body/graph budgets and all profile checks.
Do not widen legacy raw/provider/allocator domains or generic/owner contracts.

The existing unit latch remains valid: i < bound <= maximum < 2^64 implies
i+1 <= maximum and i+1 < 2^64. Reuse the quantified Bounds.lean lemmas without
new axioms. Its binding isolation/capture/native obligations remain separate.
Every unrelated arithmetic, narrowing, byte, call, resource and failure guard
stays in place. Continue visits the latch once; break/return bypass it. No loop
unrolling proportional to the endpoint, arbitrary starts, new literal defaults,
steps, parallelism or termination guarantee is added.

Freeze Source and independent literal histories before implementation. Test high
bounds with explicit early exits or real finite failures; do not claim execution
of 2^64 iterations. Retain endpoint-overflow-before-body, mutable endpoint capture,
continue, zero/singleton, partial writes and genuine narrowing failures. Exercise
the last-word latch separately as Core arithmetic evidence, not Source iteration
coverage. Verify normal tools/Core/Reference/native O0/O3 in both routes, and
preserve old refusal/compatibility histories explicitly when the ceiling changes.
No new Core operation/ABI or performance/native/whole-agent theorem follows.
