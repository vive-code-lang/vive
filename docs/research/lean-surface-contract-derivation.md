# Derive binding structure; preserve semantic contracts

The later [resumed Fable review](fable-second-review.md) completed successfully.
The quota failure below remains the earlier attempt, not current review status.
Its corrected follow-through starts with private owning-module alternatives,
not public owning contracts or new binding syntax.

Source inspection: `7154a61e4` / `ea5b0d87a`, November 16, 2026. This is
Codex's follow-up to the [first completed Fable review](fable-direction-review.md),
including a separate read-only Codex review. It is not a second Fable conclusion.
The requested second Fable 5.2 maximum-effort run ended with process 1 and a usage
limit before returning a report. Usage names Fable 5.2 and a Haiku 5.5 helper;
no completed advice or new model consensus is available from that attempt.

## Build on the delivered Lean frontend

Standalone modules, package members and framed procedures now share the Lean
frontend. Extend it rather than restoring the retired Python compiler or adding
a competing semantic graph.

[CallPlan](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Model.lean) retains full physical
formals, authored-to-physical indices, both output edges, singletons and stored
variants. [Inquiry](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Inquiry.lean) serializes those
facts; its `bind` action currently handles word outcomes, not general owning
signatures. The ownership-aware binder in
[Prepare](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Prepare.lean) checks exact carriers,
access, loans, variants and custody. Reuse it rather than copying those rules.

[Source forwarding](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Resolve/Contracts.lean) already has
bounded, memoized signature synthesis, immediate target calls and distinct
generated argument identities. Package integration now lives in
`core/Vive/Surface/Package/`, replacing the historical ModuleContract paths.
Core declarations describe physical types/occupancy, not Source refinements,
effects, finalizer choices or application policy. Package interfaces retain
richer Source facts separately. A retained formal is not a read-only promise.

## Three bounded steps

1. **Draft existing declarations.** An internal authoring experiment accepts an
   explicit provider selection and Source parameter/result types, derives
   mechanical prototype spelling and rechecks the resulting module. Start with
   retained scalar inputs and one scalar per exit. Add no grammar, default
   range, implicit grant or inferred resource policy.
2. **Reuse the ownership binder.** If useful, expose its existing checked entry
   to inquiry, then test one consumed-owner/three-arm result. Preserve all
   current refusals rather than recreating authority in a host generator.
3. **Explain planning eligibility before widening it.** Auto examines the whole
   program, including unused excluded declarations. A fixture passing explicit
   shared emission does not qualify automatic resource planning.

Inline budget errors now give structured advice for a separate explicit shared
retry. A single oversized frame can still refuse. Typing, original/staged
authority, capability and publication checks remain unchanged.

## Independent obligations before resource derivation

These are prospective controls, not a frozen or executed new runtime packet.

| Case | Required observation |
| --- | --- |
| Same word, different Source domains | Explicit `Code = 0..63` still guards64; Err0 remains data. |
| Provider writes a retained scalar | Preserve Source snapshots; occupancy does not imply purity. |
| Reordered parameters/formals | Preserve exact names/indices; reject missing, duplicate or invented names. |
| Same owner carrier, different finalizers | Keep Source nominal policies distinct. |
| Consumed owner returns three alternatives | Settle only the selected returned owner; no original-owner second cleanup. |
| Changed variant, loan, paired root or host ownership | Refuse unsupported authority and missing grants. |
| Equal API, changed provider body/closure | Preserve original/staged freshness; API equality is insufficient. |
| Primary failure plus failed cleanup | Preserve explicit policy and consumed/retained errors, including the close-error holdout. |

Use Source → Core admission → Reference/native execution, with native
bytes/events where scores hide effects. Keep original, additive and reused
histories separate. The fresh Lean writer replay does not qualify generated
bindings, general OS uncertainty, durability or native refinement.

## Cost and syntax gates

The first bounded [drafting experiment](../../surface/authoring/binding-drafts/README.md)
is implemented. Its seven-context explicit/draft replay passes 28 Reference and 56
native observations at `034e3dce7`, including a provider that writes retained
inputs, Err0, invalid error64 and unchanged failure sentinels. The candidate
template plus mapping costs130/133 tokens versus explicit Source 103/105;
provider 126/126 and generator 790/803 remain separate. This mapping presentation
loses before unmeasured teaching/query/repair costs. Keep it internal; prioritize
reuse of already checked contracts instead of a new per-binding sidecar syntax.

Current `inspect` already exposes the actual ownership-aware plans for a fully
checked module. Reuse it where sufficient. Extract another inquiry only for a
demonstrated missing use case; partial signatures lack the module's resource and
finalizer context. The earlier proposal to unify inquiry is conditional, not a
reason to create a redundant entry point.

Compare ordinary explicit prototypes, generated ordinary prototypes and only
then dedicated binding syntax. Count mapping inputs, provider lookup, teaching,
repairs and generated text. Reuse existing modules when sharing a contract
already removes repetition. Omitted refinements or named outcomes are not free
savings. Mechanical derivation alone establishes no minimum 2x whole-agent gain.
Keep scalar/resource/composition/maintenance families and source/visible/provider
totals separate; require repeatable gains over strong equivalent controls.

## Prior art and Core follow-through

MLIR's [interfaces](https://mlir.llvm.org/docs/Interfaces/) let generic analyses
query operation-specific semantics, including explicit inlining legality. For
Vive, reuse the checked plan instead of branching on source spelling; this
does not remove custody checks or require adopting MLIR.

[cbindgen](https://github.com/mozilla/cbindgen/blob/main/docs.md) derives headers
from actual public APIs and follows referenced types. Vive can derive mechanical
structure similarly, while keeping richer range/resource policies explicit.
Header generation does not demonstrate lifecycle inference.

LLVM's [remarks](https://llvm.org/docs/Remarks.html) distinguish successful,
missed and analytical feedback. Planning advice should likewise remain separate
from semantic admission. These public documents were reviewed November 16;
they are references, not pinned benchmark inputs or performance evidence.

Keep the C backend, canonical ABI and current graph as controls. Attribute
retained code/adapter/runtime roots first. Then test one-word-plus-status carriers
with target code inspection, with/without LTO and failure/sentinel/write-back
controls. Representation-class sharing follows with nominal/destructor/callback
identity and full dispatch/setup accounting. No new backend, representation,
mandatory runtime or optimization default is selected here.
