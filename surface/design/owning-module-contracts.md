# Public Source-only owning contracts

Status: design candidate after private [S-MODULE-012](../spec/SPEC.md#s-module-012).
No implementation or API adoption. The [private module packet](../tests/modules/private-owning-variants/CONTRACT.md)
and its informed execution evidence remain separate from this proposal.

Purpose: reuse a resource family's explicit domains, owner types, finalizers,
phase outcomes and operations while independent clients keep their own policy.
This differs from S-MODULE-012, which hides the whole policy behind scalar APIs.

Build on existing public opaque resource modules (S-MODULE-005), exact named
variant binding and existing Source-only API flags. Initially retain one private
Core provider, one consumed owner per call, one owner plus at most one scalar per
owning arm, scalar other arms, no nested sums/Results/records/pending/loans or new
native owning ABI. Preserve qualified Source identities and explicit finalizers.

Before promotion, verify owner-origin authority THROUGH a named outcome:
Resolve.checkFunction currently collects direct resource leaves from the Source
signature, while a named sum is not itself a resource. A future public owning
sum requires checking its resource payloads too. Today S-MODULE-012's public-sum
refusal protects that path; this is a prerequisite, not a current demonstrated
binding bypass. Do not relax the public-sum gate without closing this condition.

Independent cases to freeze before execution:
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
