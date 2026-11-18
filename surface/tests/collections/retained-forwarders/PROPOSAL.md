# Strict retained-pair Source forwarding

Proposed commit: `feat(surface): admit checked retained-pair forwarders`

Status: source-only proposal, no build, target execution, Git mutation, or tracked edit. Root owns adoption and qualification. Existing S-LIBRARY-021 remains the published behavior; its independently authored cases are controls, not evidence for this draft.

## Concrete contract

Expose an existing private checked two-edit provider through an ordinary public Source wrapper, including the existing imported export shorthand. The wrapper must resolve to precisely one `return target(formalA,formalB)` statement. Both parameters are explicit `.edit` ordinary resources with finalizers; the result is the identical singleton-domain scalar Result of the target. Both checked inferred effects and declared effects are empty. There are no scalar extras, binds, assignments, branches, constructors, cleanup, acquisition, arithmetic, retries, or additional calls in the wrapper. The two arguments must resolve through the actual checked origin table to the two distinct original formal tokens, with exact target Source nominal types. Their order may differ only when the checked target types admit that order.

Certification starts only at actual typed private provider definitions satisfying the existing retained-pair header. Pipeline has already prepared and checked those bindings against the real Core catalog before `Signatures.resolved`. A finite reverse-edge work list admits strict wrapper chains reaching a seed. No prototype, unseeded cycle, arbitrary two-owner Source function, public two-edit provider, or same-storage nominal supplies authority. Existing Source/module/forward expansion budgets remain unchanged.

This is internal typed route metadata, not a proof object or an unforgeable capability. Raw callers of compiler APIs remain responsible for supplying authentic checked metadata, as before. No CLI/provider JSON knob or caller-supplied bypass set is added.

## Exact guard placement

`Ownership.Signatures.retainedPairCalls` derives the shared callable-name set and per-wrapper facts from `CheckedFunction` and `TypeEnv`. `Signatures.resolved` skips the ordinary one-owner body cap only for a derived wrapper. All other resolved checks remain active. Existing `directCallReturn?` remains unchanged: its named-result convention is unrelated to this scalar Result forwarding profile.

`Ownership.prepare` reuses the derivation and preserves its existing untyped private-provider seed collection for raw API compatibility. Every call to a seed or certified wrapper runs `checkRetainedPair`. Ordinary external callers still require distinct locally owned named duties, exact nominal identity, no operand temporary, and ordinary finalized resource types. Source borrowed formals remain refused everywhere except inside the exact certified wrapper's immediate target/call site. At that site each live duty must be retained and its identity must match the corresponding original formal token captured by the checked origin table. Repeated spelling, aliases to the same duty, or shadowing do not grant permission.

The existing mode loop leaves both edit duties live. The wrapper's expected initial retained duties therefore match its exit state without cleanup or owner movement. Existing shared/inline call lowering already forwards typed arguments and preserves the caller's owner snapshots; no new physical call-slot convention, layout, Core operation, provider mapping, or native ABI is proposed. Actual native qualification is still required before claiming this route works.

## Existing compact spelling

`Resolve.Contracts.Forwards.resolve` already emits a singleton return-call and gives generated formals distinct ordinals. It preserves the immediate alias target. That exact expansion is why the closure must include wrapper-to-wrapper forwarding, rather than recognizing only direct provider calls. The owner module still authors the explicit public wrapper around its private provider; downstream modules can use `pub append = bag.append();` without new grammar.

Public inputs still require the resource and domains to be public. The public resource's existing checked finalizer remains authoritative. Provider binding remains restricted to the defining module. Existing public native owner-entry refusal remains intact: this proposal changes a callable Source library boundary, not host entry ownership transport.

## Minimal executable packet recommendation

Use the current retained-pair collection candidate as the ordinary scalar-root client and preserve all ten literal expected histories unchanged. Make a new additive module treatment: move its already checked Vector providers and public Numbers/Capacity/Item/Done contracts into `bag.vive`, add the explicit wrapper below, import bag from the client, and qualify names. Add `bridge.vive` using the existing shorthand, then let a second client treatment call bridge.append. These are two independent composition treatments over the existing matched scalar client/control; neither alters the original packet. Actual API literals should retain canonical bag resource/domain names and private `bag.append_impl` authority.

Freeze before execution. Required positive observations: append fits; refused capacity retains both original contents; donor empty; zero capacity; donor reuse; selected guard trap; subsequent reverse cleanup. Original ten histories already contain those value/lifecycle oracles; do not recalibrate them from outputs. Both Source call modes and the existing actual provider control should be compared. API owner wrappers themselves are not native entries; only the existing scalar-root Report entry is exported.

Required narrow additive refusals, each paired with an admitted exact wrapper/control:

1. Client calls wrapper with the same live owner twice: retained-pair distinct-duty refusal.
2. Wrapper returns `append_impl(vec,vec)`: not certified; existing two-owner body cap refuses before execution.
3. Add an ordinary binding before the return: not certified, existing two-owner body cap refuses. This is intentional even if the binding looks harmless.
4. Change either wrapper mode to take/view or its result contract: not certified or existing higher exact type/mode check refuses; do not guess which diagnostic before source admission baseline.
5. Replace target by an unbound/forged same-storage resource provider: existing provider/nominal authority refuses; wrapper derivation grants no provider permission.
6. Direct native export of the owner wrapper remains refused by the existing owner-entry boundary. Default one-owner collections and scalar forwarding retain their existing outcomes.

Also component-check exact retained formal identity permission versus a different site/formal; use real decoded catalog/Frontend metadata. Do not fabricate a marked certificate or infer general Source retained-borrow calls from this wrapper-only route.

## Remaining integration questions

The patch is intentionally uncompiled. Root must confirm parser/typechecker syntax, real generated `origins` for export aliases, graph linkage/effect inference, and actual inline/shared rendering under the matched packet. No demonstrated deeper Core or ABI dependency was found. If another existing route denies the new actor earlier, retain that receipt and qualify a separate minimal route change; do not weaken unrelated graph or native gates.
