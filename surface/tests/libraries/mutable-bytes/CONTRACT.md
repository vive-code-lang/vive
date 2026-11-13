# Whole-root mutable byte connector

Candidate after static byte forwarding `d4f2bd6e0`. This is a first mutable-data
connector, not scoped collection traversal or general references. Reuse existing
`edit input:Bytes` syntax; parsing alone grants no writable authority.

## Checked capability and scope

Keep a distinct internal mutable capability. A readonly Bytes binding MUST NOT
satisfy a mutable formal. Neither permitting the `edit` token alone nor changing
all Bytes carriers to mutable is acceptable. Public API/context retain source
`Bytes` plus explicit `edit`, with a separate `scalar-0-mutable-bytes` profile;
old readonly APIs/fingerprints and physical `bytes` carriers remain unchanged.

Admit one whole incoming mutable root per function in one standalone normal
module, with scalar domains/Bool/outcomes and ordinary acyclic helpers. Existing
scalar control flow/count iteration may compose with it. No mutable windows,
imports/forwarders, multiple roots, implicit readonly reborrows, host/Words,
resource/record mixtures or escaping/local/result descriptors in this first
slice. Check unused declarations too. An ordinary domain named Bytes remains an
ordinary domain. Raw/internal controls receive no new capability.

Bind private prototypes only through the explicit checked provider. Its actual
formal must be `mutbytes`, occupied and retained on both ordinary exits, with
matching scalar inputs and exact supported result payloads. Check this separately
from source admission. Emit ordinary Core procedures/adapters and preserve the
one descriptor; never scalar-copy or recreate its authority. No new Core opcode,
Core implementation, public allocator or mandatory runtime is selected.

## Effects and failure

Core loads/lengths/stores already accept mutable bytes. A failed checked byte
store changes no bytes; bounds and byte-value checks precede the write. A larger
provider may write and then refuse. Source MUST preserve those effects and the
ordinary Err payload. Failure is not rollback. Earlier successful writes remain
when later Source arithmetic/domain checks trap; trap outputs stay unpublished.
Keep whole-call mutation and result publication distinct.

Preserve left-to-right operand/helper evaluation, original byte indices, checked
numeric guards and exact provider outcomes. Native exports use writable pointer
plus length and Core's actual result-pointer/range guards. Invalid overlaps must
refuse before effects; empty ranges use Core's stated extent rules. Native C,
provider implementations and host/compiler boundaries remain trusted rather than
newly proved. No speed, binary-size or complete-agent gain follows from admission.

## Independent gates before implementation

Freeze minimal checked Core load/store/length controls and Source contracts, API
literals, manual original/final bytes, payloads and output activity before code.
Include empty/single/multiple bytes, asymmetric indices, invalid index/value,
ordered nested writes, write-then-refuse, later trap after a successful write,
invalid successful read payload, and nonempty input/result overlap. Explicitly
separate Source and physical/native-only misuse cases; do not hide refused
partial work. Test readonly-to-write rejection, exact provider carrier and
retention mismatch, nonescape and every deferred graph/mode boundary.

Run actual Core/Reference/native controls before the Source candidate, then both
Source call routes and native optimization modes with real byte observations.
Check normal API/context and physical-source freshness separately. Preserve first
failures, unchanged readonly regressions, exact captured tools and small commits.
Both specs/shared contracts require review before adoption; no Core lock refresh
is implied by Source-only elaboration. Scoped resident traversal still needs an
explicit provider/callback authority design and remains a later step.
