# Native support boundary

Library algorithms belong in ordinary checked Vive. The native backend lowers
those instructions to C, derives concrete layouts and calls the remaining host
support. The C compiler, allocator and OS adapters remain trusted.

The experimental owning-Rust path uses [host_owned_storage.h](host_owned_storage.h)
for target-aligned backing allocation and the host's monomorphized drop shims.
The [owning-host guide](../tools/host_owned/README.md) describes its separate
admission, generated raw/typed entries and trusted provider contract.

The allocation-result boundary uses an empty volatile assembly input on GNU
compatible compilers. This keeps the real request observable without replacing
the allocator's pointer identity. The portable volatile fallback is unchanged.
Independent refusal tests cover Clang/GCC, optimization and LTO, including real
libc failures under a memory limit. The vector timing cohort found no measurable
speedup from this change; it preserves information for general optimization.

| Responsibility | Source |
| --- | --- |
| Vector, map, set, deque and other collection algorithms | [`../std/`](../std/) |
| Structural key algorithms | [`../std/structural_keys.vive`](../std/structural_keys.vive) |
| Packed-byte map elaboration to checked source | [`../Vive/Values/ByteMap.lean`](../Vive/Values/ByteMap.lean) |
| Typed layouts, structural disposal and native instruction rendering | [`../Vive/Values/`](../Vive/Values/) |
| Allocation, initialized storage and host view admission | [`values.h`](values.h), [`allocation.h`](allocation.h) |
| System-machine storage, saved words and thread launch | [`runtime.c`](runtime.c), [`runtime.h`](runtime.h) |
| Linked channel, publication and transaction adapters | [`channel.h`](channel.h), [`publication.h`](publication.h), [`transaction.h`](transaction.h) |

Vector insertion/removal and sparse gap growth execute the checked transfers in
their Vive library bodies. Packed-byte maps elaborate to checked instructions
and use the same emitter. There is no algorithm-specific C replacement for
these bodies. General optimizations may simplify their instructions or remove
proved-redundant checks. Individual checked exchange/swap instructions lower
field by field for records and descriptors; the source loop remains intact.
Optimizations must not bypass the source with a separately
maintained implementation of a library algorithm.

The earlier vector-loop and sparse-gap recognizers and packed-map C emitter
did bypass those bodies. Removing a named C helper while emitting the same
algorithm from the compiler was relocation, not a native-Vive migration. Their
historical measurements do not describe the corrected compiler.

The checked [compaction procedure](../std/compaction.vive) takes and keeps
unread elements until the gap is empty or the unread suffix is exhausted.
`compact.close` then transfers the original buffer descriptor in constant
time. A refused close preserves the cursor and leaves the output vacant.
Generic closed control-flow certificates can remove a read, keep or exhausted
close check when actual interpreter histories prove its refusal impossible.
The remaining operations use their original checked transfers and typed
assignments. These proofs do not certify the C renderer or establish a speedup.

Allocation and growth, sparse occupancy bookkeeping, view admission, and
compiler-derived structural disposal still use C. In particular,
`CLayout.emitDrop` generates container traversal. The current backend
generates C instructions from checked Vive. The compaction model proves
element order. Native ownership and allocation behavior have separate replay
tests.
