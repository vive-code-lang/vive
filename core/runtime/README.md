# Native support boundary

Library algorithms belong in ordinary checked Vive. The native backend lowers
those instructions to C, derives concrete layouts and calls the remaining host
support. The C compiler, allocator and OS adapters remain trusted.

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

C implementation remains in allocation/growth, sparse occupancy bookkeeping,
view admission, compaction finish, and compiler-derived structural disposal.
In particular, `vv_compact_finish` still moves the unread suffix, and
`CLayout.emitDrop` still generates container traversal. These are existing
primitive/runtime implementations, not completed Vive ports. Narrowing those
boundaries requires real checked-source implementations and separate safety
and performance validation. Generating C instructions from Vive is the current
backend; this work does not replace that backend or prove native refinement.
