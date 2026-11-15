# Bounded scoped scalar pair

The bounded first connector is implemented at9467424a4; its [fixed qualification](../tests/concurrency/scalar-pair/QUALIFIED.json) is separate from the broader S5/S6 candidate. Core already provides checked two-procedure
`parallel` dispatch. Start from [VC-008](../spec/SPEC.md#vc-008) and
[the Core source example](../../core/spec/examples/storage-parallel.vive).

The first slice has one scope-owned child plus one foreground computation:

```vive
scope jobs {
    child := (spawn jobs { return right(m,seed); })?;
    foreground := left(n,seed);
    background := await child;
    return Ok(foreground+background);
}
```

Here `jobs` names the scope; `child` names its observation. This bounded development form is implemented; production syntax remains unfrozen. Core's right arm runs the
child and its left arm runs the foreground continuation. One dispatch preserves
this single launch gate. Two independently fallible Source spawns MUST NOT fuse
into one dispatch: that loses first-child-runs/second-launch-refused histories.
Those need nested explicit gates and a separately selected parent-refusal versus
child-failure settlement policy. Keep that extension deferred. Compare a compact
structured-pair form against this control under the token/task protocol.

Select an explicit spawn capability and public effect contract before admission.
The general effect syntax is still a candidate; current pure scalar signatures
must not silently acquire thread-launch authority. Context/API fingerprints must
expose the selected contract. Child purity must be established transitively,
rather than inferred from an optimizer summary or a callable's name.

Keep capture evaluation and dispatch distinct. Initially restrict child call
actuals to scalar names/literals, with exact contracts, so lowering cannot move
an arbitrary child expression's trap into the parent before launch. Reject
providers, owners, views, host access, observation escape, nested spawning and
an early parent exit before the child is settled. Broader effects/captures need
their own checked contracts. Worker calls must become real Core procedures in
both requested call modes; ordinary source inlining is not a parallel dispatch.

Every scalar actual occurrence needs a fresh physical capture slot, including
repeated names within one worker and equal literals. Core's parallel allDiff
check does not inherit ordinary read-only call repetition; the frontend currently
auto-clones only incoming byte descriptors. Snapshot each scalar explicitly.
The original sum-only packet cannot distinguish swapped results; the separate
[ordered holdout](../tests/concurrency/scalar-pair/ORDERED.md), frozen293e761b7,
checks15 against swapped18 without changing the original eight histories.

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

The first [Source packet](../tests/concurrency/scalar-pair/README.md) is frozen at
`224e2d59f`: eight ordinary value/trap contexts, a separate native-only launch
refusal and six semantic misuse forecasts. It now passes fixed Source/Core/Reference/native replay on GCC and Clang.
Its explicit `!{spawn}` and singleton error domain remain the first contract to
admit; no magic error-type spelling is required. Build authority/API fingerprint
support before scope lowering, then qualify actual worker Core under both call
modes. Public effects and transitive pure-worker checks cannot be omitted simply
because this example contains no foreign calls.

The post-join scalar-control extension reuses ordinary branches, loops and early
returns after the observation is settled. See [the independently frozen packet](../tests/concurrency/joined-control/README.md). It adds no second launch or resource capture.
