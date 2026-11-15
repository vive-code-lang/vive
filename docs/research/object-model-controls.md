# Object models and call transport: the evidence

This cross-layer study tests the proposed separation of data types, semantic
use and physical calling conventions. It retains two independently authored
experiment sets and a separate Root qualification. The [joint direction](value-use-and-call-transport.md) is now reviewed; these
controls select no new language default or ABI.

| Evidence | What was actually checked | Important limit |
| --- | --- | --- |
| [Astra controls](results/object-model/astra/README.md) | Copy/Clone/move/Drop, identity, callbacks, cross-crate leaves, opaque shared-library calls and pinned handles | Thirteen historical runtime invocations and three intended Rust rejections; source/codegen observations, no timing |
| [Opus controls](results/object-model/opus/README.md) | E1–E9 cross-unit, target, capture, sharing and construction probes; R1–R4 footprint, pinning, publication and callable-mode controls | Compile-only targets/Go cases and invalid lifetime examples remain explicitly separate from valid runtime evidence |
| [Root qualification](results/object-model/root/README.md) | Fresh 67-command transport replay, three runner-failure controls and actual Core summary queries against an independent finite oracle | Finite functional/abstract checks; no new native theorem, complete inference proof or current-Core promotion win |

The Opus R1 footprint log is available in a private release. Run `python3 scripts/artifacts.py restore opus-r1-curated-log --from release` for the original curated 5,922-byte log. Its [recovery record](results/object-model/opus/log-recovery.json) gives the restored path and distinguishes the curated file from the longer source capture.

## Findings that constrain the design

Rust already optimizes across crates. In the retained rustc 1.87.0 / LLVM 20.1.1
x86-64 Linux O3/no-LTO build, `probe_plain`, `probe_hinted` and `probe_generic`
share a five-byte arithmetic body. The address-taken out-of-line leaf retains its
entry. Larger bodies expose real visibility differences. This disproves the
blanket absence claim, without guaranteeing every call will inline.

Semantic ownership transfer, user-defined copying/movement and physical bit
movement differ. Register transport does not grant permission to duplicate or
discard an owner. Moving a handle can preserve its pinned pointee; taking a local
address need not preserve the caller's identity or permit a returned loan.

Readonly access and no retained pointer do not establish snapshot equivalence.
Identity, alias/callback mutation, the copied representation and its observation
interval matter. Output forwarding must preserve refusal publication and later
payload validation. Target result carriers and aggregate conventions differ.

These findings support investigating separate, communicating judgments rather
than a global escapable-T bit or a register/memory category on every source
type. They do not choose a default between snapshot/place/frozen borrowing,
strict all-value linearity/capability-governed use/current copying, or competing
generic-sharing architectures. Equivalent-contract optimization trials and
policy comparisons are different experiments.

## Failures are retained

The [corrections](results/object-model/opus/CORRECTIONS.md) preserve initial
non-discriminating probes, missed diagnostic predictions, filtered/incomplete
historical transcripts, the unrun Go result and invalid lifetime experiments.
Historical report pages have explicit qualification banners. Original source
hashes and declared curation transformations distinguish observations from
later interpretation. No result is relabeled by normalization or publication.

Current Core already has SSA/places and input promotion. Its closure theorems,
the finite summary probe and the trusted native renderer have different scopes.
The research must identify a useful current-Core opportunity before proposing
another flow-sensitive pass. More internal facts alone are not an adoption gate.

Follow-up: [issue #301](https://github.com/vive-code-lang/vive/issues/301).
Whole-agent minimum 2x, complete feature-matched deployment savings and general
native correctness remain open. Mojo, Swift and OxCaml source review is not an
execution of those compilers. Current Surface/Core meanings remain unchanged.
