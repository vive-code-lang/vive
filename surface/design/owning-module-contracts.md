# Public Source-only owning contracts

Status: bounded Source-only [S-MODULE-013](../spec/SPEC.md#s-module-013) implemented
at `3ec7f7dd0`, after private [S-MODULE-012](../spec/SPEC.md#s-module-012).
The public packet at `f8c9c8083` passes real Source → checked Core → Reference/native
execution. The [private module packet](../tests/modules/private-owning-variants/CONTRACT.md)
retains its own informed evidence; the public gate does not relabel it.

Purpose: reuse a resource family's explicit domains, owner types, finalizers,
phase outcomes and operations while independent clients keep their own policy.
This differs from S-MODULE-012, which hides the whole policy behind scalar APIs.

Build on existing public opaque resource modules (S-MODULE-005), exact named
variant binding and existing Source-only API flags. Initially retain one private
Core provider, one consumed owner per call, one owner plus at most one scalar per
owning arm, scalar other arms, no nested sums/Results/records/pending/loans or new
native owning ABI. Preserve qualified Source identities and explicit finalizers.

The implemented owner-origin check follows resource payloads through a named
outcome, including a zero-input factory's result. Same-module public resource
visibility and exact private finalizers are checked before binding. The earlier
private-only gate protected this previously unreachable path; its refusal is
historical evidence, not an exploitable old public API. Incoming owning-sum
parameters and broader inferred/forwarded carrier returns remain separate
profiles, with explicit refusals rather than implicit convention inference.

Independent controls frozen before their respective execution:
- An operation binds its own module's declared public resources and owning sum.
- An outside client cannot bind a no-owner-input factory returning that sum,
  even when the Core carrier matches and the private Source prototype is typed.
- An outside client cannot bind an operation consuming an imported owner.
- A public sum cannot expose a private resource or numeric refinement.
- A public resource requires its exact checked consuming finalizer.
- Private finalizers cannot be directly invoked by the importing source, but
  compiler-generated trap cleanup must resolve them in their defining module.
- Equal physical resources with distinct Source policies remain distinct.
- Different clients use the same contract with explicitly different retry,
  discard and error-precedence policy; no normal-exit settlement is inferred.
- Stored owning results move once, match exhaustively and settle selected owners.
- Source API/context includes required public type closure, access and Source-only
  classification; no native export or edit/provider authority follows from it.
- Provider/body edits with the same API invalidate original/staged authority.

Reuse prior writer histories only with attribution. Add a discriminating new
policy/client and ownership-authority controls; retain old CloseErr7 and same-score
native effect faults. Run Source/Core/Reference/native including actual file
bytes/events and false-output sentinels. Full source and complete task costs
charge the shared contract/provider, context, query, teaching, repair and failures.
Give a strong factored Core control the same reuse; no repeated-client or minimum2x
claim from one tiny wrapper. Update paired specs and VC-003/005/007/012 before any
admission change. No new spelling, backend or object model is selected here.

Start from the [current plan](../PLAN.md) and [corrected review](../../docs/research/fable-second-review.md). Preserve every general resource profile, including SSH; the writer is a bounded control, not the definition of resource management.

## Execution checkpoint

The [public receiver](../tests/modules/public-owning-contracts/check.py) at
`f8c9c8083` passes all149 expected commands (147 zero and two missing-grant
refusals). Original six writer histories plus three separate cleanup controls
produce18 Reference/36 native observations; six reused same-score replay faults
are detected. A later CloseErr7 holdout adds2 Reference/4 scripted-native score
observations only. These are informed reuse, not new independent physical cases.

The [second client policy](../tests/modules/public-owning-contracts/POLICY.md)
adds one independent policy over the retained DirtyLeft7 stimulus. It discards
rather than retries:2 Reference/4 native observations match literal2650112,
actual file `[17]`, discarded suffix `[33]` and zero retries. This demonstrates
that a shared ownership contract does not force a shared settlement policy.
Both explicit emitters preserve existing Core grants and selected cleanup.

Next qualify complete normal edit/build transactions and matched whole-task
costs against equally factored Core. The targeted original/staged provider-body
freshness probes remain a narrower gate. General incoming/returned carriers,
expression arms and inferred settlement require their own contracts and tests;
no current cost, minimum2x, native-refinement or broader resource guarantee follows.

## Direct returned stored outcomes

[S-MODULE-014](../tests/modules/public-owning-returns/CONTRACT.md) now admits
one exact checked provider call through a typed one-owner helper. Its bounded
standalone gate preserves selected-owner cleanup and explicit caller policy;
this does not admit general carrier constructors or incoming owning sums.
