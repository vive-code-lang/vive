# Bounded read-only byte libraries across Source modules

Candidate after CRC program31f9e46f6 and measured Core/Surface study0aeafc5fd.
No admission is granted by this document. Prefer reusable typed library calls
over handwritten replacement kernels when their contracts/behavior match; the
M5 study is one platform/workload, not a universal speed or size claim.

## Narrow initial scope

Admit a normal standalone client importing one unchanged CRC Source library
through the same explicit checked Core provider. Expose client whole/window
wrappers using the imported public Reply/Crc/Count identities. Both client and
library must provide a public defined function with an incoming builtin Bytes
view. A scalar-only side, an unrelated unused import or private prototypes alone
do not qualify for this byte-library admission. Keep exactly one
incoming readonly builtin Bytes root per byte function and the existing checked
helper/window frames. No implicit view copies, stores, returns, escape or root
creation; no new ABI, numeric default or Core operation.

The maintained algorithm remains algorithms/crc32/candidate.vive. A fixture may
copy its exact committed bytes to crc32_bytes.vive in a temporary module tree;
record this explicit reuse instead of inventing a second implementation. Client
prototypes/functions do not acquire access to the library's private checksum,
read_size/read_first or Byte domain. Canonical nominal identities and existing
public/private/source/procedure boundaries remain authoritative. Same-shaped
local domains do not silently become imported domains.

Initially exclude transitive/additional imports, resources, host objects, Words
views, projection groups and operation units throughout the complete graph,
including unused declarations. Preserve other existing raw/internal fences.
Ordinary scalar-only module behavior must remain unchanged. Builtin Bytes must
be classified lexically/in its owning declaration, never by substring or a
shadowing ordinary domain. Private Core bindings stay owned by the defining
Source module and map only through the supplied checked provider.

## Authority and independent gates

Validate complete original parsed groups before linking and reconstructed
Linked declaration partitions afterward. A partial/stale/forged authority set
MUST NOT become valid because the old one-module cardinality check was removed.
Reuse existing module authority/visibility machinery; do not trust a caller's
boolean claiming that an arbitrary Linked object is complete. Completeness is
checked against the actual parsed graph and current declaration tables, not
cryptographic provenance for arbitrary hand-built Python objects outside that
Source interface. Alias/public membership and partition relationships must match
those authorities; omitted source text cannot be authenticated from invented
metadata alone.

Freeze client sources, exact imported bytes, public APIs and refusal expectations
before code. Cover whole/window forwarding, nominal mismatch, private helper/
prototype/domain access, forbidden unused graph members, shadowed Bytes, raw
profiles and incomplete original/Linked records. Retain original refusals with
explicit positive adoption only for the selected two-module normal slice.

Then qualify actual Source/Core/Reference/native with the explicitly reused CRC
values/byte inputs, valid empty/offset windows, invalid bounds, ordinary provider
Err, unchanged input bytes and output publication. Both requested helper routes
may share checked frames and are not independent algorithms. Keep Source-only
misuse, runtime, normal API/context/dependency edits/stale revisions and complete
agent costs separate. Changes to imported Source must refresh existing revision
closure and cannot silently reuse stale metadata.

Review both specs/shared manifest before adopting this additive admission.
No lowerer/Core/ABI change is expected from read-only inspection; any actual gap
needs its first failure preserved and a focused intended-contract regression.
Performance, deployment, general borrowing/modules and whole-agent minimum2x
remain open. No new physical representation or calling convention is selected.
