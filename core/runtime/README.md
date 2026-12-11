# Native support boundary

Generated workers call the runtime for storage, host services and platform operations. If you are linking a worker, follow the [native export guide](../tools/native.md) for the headers and source files your profile needs. If you are changing a worker, trace the operation from its checked source to the host service it calls. The [Core design](../DESIGN.md#implementation-boundary) describes which parts the model covers.

## Include the host or worker header

A generated C or C++ declaration that uses host state includes [vive_abi.h](vive_abi.h). It supplies view and storage layouts, typed loans, reusable word workspaces and disposers. A host that also calls worker helpers directly should include [vive_core.h](vive_core.h) itself. When shipping generated C, keep the runtime headers together. The [Python staging command](../../python/README.md) copies the full set.

With C++20, define `VIVE_CPP_SPANS` before including a generated header to use [`get_if` for fresh results](vive_results.h). [Plain range adapters](vive_spans.h) borrow a contiguous view for the duration of the call. Retained loans, bound calls, wrapped owners and callbacks use [vive_borrowed.h](vive_borrowed.h). Include that header directly when you need its adapters independently of an exported signature.

The [worker preamble](../Vive/Core/Native/Callable.lean) depends on the reachable types of each worker or inline package body. A scalar worker imports word operations and range checks for result pointers. Views, buffers and sparse slots add their own helpers. [vive_core.h](vive_core.h) lists all worker helpers in dependency order. The [Lean proof clients](../../proofs/lean/ViveProofs/Renderer/Header/Input.lean) read that list and expand its local includes before checking layouts, conditional macros and function bodies.

## Find the implementation

| Operation | Where to look |
| --- | --- |
| Collection operations | The [standard library](../std/README.md) implements the algorithms, including [structural keys](../std/structural_keys.vive). [Packed-byte map elaboration](../Vive/Core/ByteMap.lean) produces checked instructions. |
| Layout, transfers and disposal | The [native emitter](../Vive/Core/Native/Emitter.lean) generates typed assignments and calls into the [host range checks](vive_ranges.h) and [view and copy helpers](vive_views.h). `CLayout.emitDrop` generates traversal for structural disposal. |
| Word operations | [Arithmetic, bit counts and lane masks](vive_words.h). |
| Owning storage | [Word owners, dense buffers and compaction cursors](vive_buffers.h) and [sparse slot membership and relocation](vive_slots.h). |
| Heap allocation | [Allocation result](allocation.h) preserves the observable success or refusal. [Allocator fixture](../tests/integration/allocators/README.md) exercises a host allocator. |
| Service state and concurrency | [runtime.c](runtime.c) and [runtime.h](runtime.h) manage saved words and thread launch. The [channel](channel.h), [publication](publication.h) and [transaction](transaction.h) adapters implement the service protocols. |
| Process and OS facilities | [Program startup](program.c), [OS operations](os.c), [synchronization](sync.c) and [owned channels](owned_channel.c). |
| Floating-point environment | [Platform control](ieee_control.h) admits and restores thread state. See also [scalar operations](ieee.h), [half precision](ieee_half.h) and [lanes](ieee_lanes.h). |
| Owning Rust values | [Host storage](host_owned_storage.h) uses target alignment and monomorphized drop shims. See the experimental [provider contract](../tools/host_owned/PROVIDER.md). |
| Compiler source reads | [Source I/O](source_io/ViveSourceIO.lean) calls a native regular-file reader from Lean during compilation. |

## Preserve an observable refusal

A program can allocate a buffer, drop it immediately and still branch on whether allocation succeeded. Clang can otherwise eliminate the allocation and erase the refusal branch. On Clang and GCC, `vv_allocation_result` passes the allocator's pointer as an input to empty volatile assembly, then returns the same pointer. The compiler can still track its identity. The portable path uses a volatile pointer. The [allocation study](../bench/derived-keys/README.md) records the failed case and the corrected comparison.

Keep collection algorithms in checked Vive. Vector insertion, removal and sparse gap growth use the checked library transfers. A general optimizer may remove a proved-redundant check or lower a swap to field assignments. A handwritten C implementation of the entire loop would bypass the checked procedure. Earlier timings of such replacements describe their historical implementations.

For example, the [compaction loop](../std/compaction.vive) moves unread elements into the gap until the cursor can close. A successful `compact.close` transfers the original buffer descriptor in constant time. A refused close keeps the cursor live and the output vacant. A control-flow certificate may remove a refusal check when the interpreter histories establish that it always succeeds. The model proves element order. The [native replay](../bench/compact-finish/README.md) exercises ownership and allocation behavior in the emitted code.

## Check a change

For a protocol change, [run the service](../tools/native.md#standalone-programs) with the same input in the reference interpreter and native process. Compare returned rows, messages and transaction receipts. For storage changes, choose a [library operation](../std/README.md) and exercise both its success and refusal paths. Use the [differential harness](../tests/integration/differential/README.md) to compare observations across executors. A model theorem covers the modeled transition. C rendering, allocation, host providers and the OS require native checks.
