# Bounded scoped scalar pair

This is an S5/S6 implementation candidate after one-owner product composition,
not implemented Surface concurrency. Core already provides checked two-procedure
`parallel` dispatch. Start from [VC-008](../spec/SPEC.md#vc-008) and
[the Core source example](../../core/spec/examples/storage-parallel.vive).

The first useful slice should have two pure private scalar workers, explicit
scope-owned observations and two immediate awaits. Reuse the candidate notation:
`scope jobs { left := (spawn jobs { return f(n); })?; ... }`.
Here `jobs` names the scope; `left` names the resulting observation. This is a
candidate design constraint, not newly admitted grammar or a frozen source form.
Compare a compact structured-pair form against it under the existing token/task
protocol before choosing a production spelling.

Select an explicit spawn capability and public effect contract before admission.
The general effect syntax is still a candidate; current pure scalar signatures
must not silently acquire thread-launch authority. Context/API fingerprints must
expose the selected contract. Child purity must be established transitively,
rather than inferred from an optimizer summary or a callable's name.

Keep capture evaluation and dispatch distinct. Initially restrict child call
actuals to scalar names/literals, with exact contracts, so lowering cannot move
an arbitrary child expression's trap into the parent before launch. Reject
providers, owners, views, host access, observation escape, nested spawning and
an early parent exit before both jobs are settled. Broader effects/captures need
their own checked contracts. Worker calls must become real Core procedures in
both requested call modes; ordinary source inlining is not a parallel dispatch.

Core dispatch has both-success, left-only, right-only, neither and unstarted
continuations. Both workers must be joined before selecting ordinary outcomes.
Do not reinterpret `unstarted` as a successful observation. General S0 spawn
explicitly forbids silently running a potentially blocking child inline;
traversal has a separate serial-fallback contract. Prefer an explicit represented
spawn refusal for this slice; the exact Source error contract remains to select.
Worker guard refusal remains a trap, distinct from ordinary spawn refusal.

Core's native renderer starts one worker on a pthread and runs the other in the
caller before joining. Inspect `core/Vive/Core/Parallel.lean` and
`core/Vive/Core/Native/Instructions.lean` at the reviewed source before admission.
Qualify actual generated dependencies and add pthread linkage only for affected
builds. Join/cancellation-disable failures that abort are outside ordinary modeled
refusal; do not claim cleanup recovery or native refinement for those paths.

Freeze independent success, repeated captures, each/both worker guard refusal,
parent pre-launch refusal and injected thread-creation refusal cases. Keep
start/join observations separate from values. Require real Source/Core/Reference/
native execution and both call modes. No speedup, whole-agent token gate or
general resource-concurrency guarantee follows from a passing pure pair.
