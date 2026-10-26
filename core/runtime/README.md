# Native support boundary

Library algorithms belong in ordinary checked Vive. The compiler derives
concrete layouts and emits storage operations; this directory supplies the
remaining C host support. Generating C is still the native backend, and the C
compiler, allocator and OS adapters remain trusted.

| Responsibility | Source |
| --- | --- |
| Vector, map, set, deque and other collection algorithms | [`../std/`](../std/) |
| Structural key algorithms | [`../std/structural_keys.vive`](../std/structural_keys.vive) |
| Typed layouts, disposal and native instruction rendering | [`../Vive/Values/`](../Vive/Values/) |
| Checked loop recognition, independent of library names | [`../Vive/Values/ElementLoop.lean`](../Vive/Values/ElementLoop.lean) |
| Allocation, initialized storage and host view admission | [`values.h`](values.h), [`allocation.h`](allocation.h) |
| System-machine storage, saved words and thread launch | [`runtime.c`](runtime.c), [`runtime.h`](runtime.h) |
| Linked channel, publication and transaction adapters | [`channel.h`](channel.h), [`publication.h`](publication.h), [`transaction.h`](transaction.h) |

Ordered vector insertion/removal and sparse gap growth have no dedicated C
helper or language opcode. The Vive libraries compose checked transfers;
native loop recognition emits bulk movement over the derived element layout.
The allocator and storage representation remain C host support. This migration
does not replace the C backend or establish a native-refinement proof.
