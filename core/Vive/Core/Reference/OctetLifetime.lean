-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Check
import Vive.Core.Reference.OctetLifetime.Lifetime
import Vive.Core.Reference.OctetLifetime.Serial
import Vive.Core.Reference.OctetLifetime.Schedule

/-!
# Temporary byte storage in Reference execution

VC-005 permits a buffer, a shared buffer reference, or an octet slice to
supply an ordinary byte argument. A shared projection can carry immutable bytes
in its descriptor. Its bounds depend only on that payload, and it
holds no region in the store. A loan materializes a fresh whole region
with `lendOctets`, prepares windows for the callee, and inserts returns
at the last uses. Inline arrays and shared slices of unrestricted scalars
can lend typed views with the same lifetime. The descriptor counts elements
and the region extent counts bytes. `OctetLifetime.certify` checks the
actual instruction graph. Each edge carries the outstanding loans after the
instruction. A live loan retains its descriptor and its source slot.
Calls and worker starts can transfer the descriptor to several formals.

`Covers.prefix` reasons about a serial provider execution up to any
instruction. `Covers.ordinary` and `Covers.unwind` apply to every finite
successful hosted schedule. The entry supplies typed arguments and a
packed region store. All vacancy indices are in range and the last
region, when present, is occupied. A store with no vacancies satisfies
this condition. The typed provider contract supplies the published
descriptors and permits writes within their mutable ranges.

`Inventory.accounts` counts a credit at the exact region and extent
held by each live lease. It includes reservations in suspended callers
and concurrent workers. `Session.live` recovers the original materialized
bytes for the source still present in its slot, and the current whole
region of the same length. `Session.prepared` gives the physical region
and bounds at a selected call. `Session.retiring` identifies the lease
consumed by a selected return. `Recovered.shared` preserves the parent
value. `Recovered.exclusive` publishes all current bytes in order with
the original capacity and length. `Session.retiringElements` recovers
the array type, extent and updated values after an exclusive call, or
the unchanged array or slice after a shared call. `Reclaimed.contents` proves the
occupied bytes of every other region survive, including when out-of-order
returns require trimming several vacant trailing regions.

Both ordinary exits restore the input descriptors, occupied extents,
region count and exact vacancy positions. `Covers.provider` and
`Running.restored` state this for the serial and hosted machines.
`Running.noEscape` shows that a region held by a temporary loan at
any worker during a run is absent after an ordinary root exit. Expiry
here means the absence of storage at that cut. The allocator can reuse
a region index on a later issuance. A mutable loan can change the
bytes of its source. The separate byte-permission proof bounds which
edits a caller may make.
-/
