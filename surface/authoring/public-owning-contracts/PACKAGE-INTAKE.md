# Existing package reuse: admission and execution

The current package mechanism already admits this writer family. No new binding
syntax or relaxed gate was needed. The first probes below are admission observations. Later execution and cache
controls have separate pins; static-authority and token gates remain open.

The [probe recipe](package-probe.py) fixes its inputs and desired outcomes before
execution. The first run at `9b7d6428b` admits the shared scalar/domain interface,
its Core and Surface implementations, the actual raw-provider dependency and
the complete public writer contract. The additive run at `27a794c1b` also admits
the unchanged maintained client as a separate dependent package. Both receivers
exit0; their exact receipts are retained with the later executable gates.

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
[implementation](https://github.com/vive-code-lang/vive/blob/9b7d6428b8ee3e0ea0de22ebce3dde6da0323fd0/core/Vive/Surface/Package/ABI.lean) and
[package guide](../../../core/design/packages.md) already define these paths.
Core/Surface domain names retain package/module identity across aliases and
source/object imports; the existing mixed-package tests cover that separately.

Source domains, alternative schemas, finalizer selection, access and error policy
remain semantic information. Physical frame equality does not authorize another
Source module's resource policy or determine those decisions.

## Completed executable gates

Reference receiver `a3dde07f3` passes21 commands: six reused writer histories,
three separate cleanup controls, scripted CloseErr7 and two same-interface
provider edits. CloseErr7 scores2125824; close7→8 gives2129920; close8→64 traps
with no result. The raw package and logical interface stay fixed while the
changed worker is checked again. The first receiver's incremental-name assertion
was corrected separately; no compiler or oracle changed.

Native receiver `affd6d2ef` passes27 expected statuses:25zero and two required
missing-trust refusals. Six histories produce12 native observations, and three
cleanup controls produce6, separately across dev/O0 and release/O3. Actual file,
event, sentinel and selected-owner cleanup controls pass. The earlier missing-
grant diagnostic mismatch is preserved as a receiver failure.

Selected `NoReceipt(Uncertain,64)` traps and releases Uncertain once rather than
finalizing the consumed Dirty. Nominal carrier headers alone do not prove this:
`Package.ABI.ranges` skips these owning carriers. Reference public scores and
native physical observations remain separate. The actor is included once inside
the static archive; the host links that archive without another actor object.

[Retained receipts and restoration](../../../docs/research/results/package-owning-reuse-linux-20261116.json)
include admission, first/corrected Reference and native attempts. Owned native
outputs/caches were retired. No native theorem, ordinary-editor freshness,
complete-task gain or wider adapter profile follows. Imported unsupported-
binding refusals still intercept the intended origin-authority path. Any future
widening must first add the intended authority controls; shared-interface owning
adaptation remains a distinct capability from this working module facade.
