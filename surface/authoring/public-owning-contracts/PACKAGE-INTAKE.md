# Existing package reuse: first admission results

The current package mechanism already admits this writer family. No new binding
syntax or relaxed gate was needed. These are admission observations, not runtime,
static-authority, payload-range or token-efficiency qualification.

The [probe recipe](package-probe.py) fixes its inputs and desired outcomes before
execution. The first run at `9b7d6428b` admits the shared scalar/domain interface,
its Core and Surface implementations, the actual raw-provider dependency and
the complete public writer contract. The additive run at `27a794c1b` also admits
the unchanged maintained client as a separate dependent package. Both receivers
exit0, with exact command stdout/stderr retained locally for the next evidence gate.

| Probe | Actual result | What follows |
| --- | --- | --- |
| Shared Byte interface and both implementation languages | Accepted | Existing `interface`/`implements` reuse works |
| Writer contract and actual provider dependency | Accepted | The bounded owning family can be prepared with dependency facts |
| Unchanged external Source client | Accepted | Ordinary imported calls already compose through package admission |
| Missing finalizer | `S_OPERATION` refusal | This malformed public resource is rejected |
| Absent private finalizer declaration | `S_LIBRARY` refusal | Do not equate this with an isolated privacy/authority check |
| Importer's zero-input factory and consuming rebindings | `S_LIBRARY` unsupported provider value type | Intended `S_VISIBILITY` path was not reached; no authority bypass demonstrated or qualified |
| Direct call to the private finalizer | Private-name refusal | Explicit source access remains refused |

The writer probe retains the complete Source contract and bindings in one Source
module. It does **not** demonstrate moving them into a shared interface and
removing their provider adaptation. That is a separate capability question.

## Existing mechanisms to reuse

`Package.memberABI` derives physical slots, input groups, occupancy and range
contracts once; `implementationHeader` supplies a Core body's frame. The
[implementation](../../../core/Vive/Surface/Package/ABI.lean) and
[package guide](../../../core/design/packages.md) already define these paths.
Core/Surface domain names retain package/module identity across aliases and
source/object imports; the existing mixed-package tests cover that separately.

Source domains, alternative schemas, finalizer selection, access and error policy
remain semantic information. Physical frame equality does not authorize another
Source module's resource policy or determine those decisions.

## Next executable gate

Run the external client's complete path through package Source → Core → Reference
using the independent scripted provider. Preserve original histories and cleanup
controls, especially selected `NoReceipt(Uncertain,64)`: owned nominal carriers
receive no scalar `Package.ABI.ranges` contract, so active payload guards and
selected-owner cleanup must be observed rather than inferred from interface text.
A later native gate must separately observe actual file/events and foreign grants.

Change a provider body without changing its interface and exercise the package
cache. Existing cache invalidation is not the ordinary editor's `E_STALE` token.
Only after these controls pass should shared-interface owning adaptation or
carrier-import support be widened. Keep the actual unsupported-binding refusals
as first receipts and add the intended authority controls before making their
currently intercepted paths reachable.
