# Systems programs the core has to express

The signatures below are candidate library APIs. Lean experiments cover borrowing, arena reuse, partial construction and completion-based I/O. The file descriptor example ran on Linux. The batch indexer also runs natively. A graph traversal, socket startup routine and kernel-backed completion reactor remain design exercises.

## A packet parser that can retain work

A length-prefixed frame parser should be able to return a header and two slices of its input. It checks that the header fits, then compares the payload length with the remaining byte count. Reading the result synchronously should need neither a payload copy nor a reference count. Parsers built with nom already return input slices and a remainder this way. [nom's `take`](https://docs.rs/nom/8.0.0/nom/bytes/complete/fn.take.html)

Consider a receive buffer that may be freed or refilled after a callback returns.

```text
with_frame(buf, fn(frame) => first_byte(frame))
with_frame(buf, fn(frame) => work_queue.put(fn() => first_byte(frame)))
```

The first callback returns an optional byte. The second can return unit while storing a closure in a long-lived queue. That closure still holds the frame. Checking just the callback's result type misses the escape. The checker needs the captured loans of a closure at every store or handoff. The Lean fragment checks closure returns and runs the nearby dangling-read counterexample. The queued-callback model keeps the parent stack read-only until the callback releases its borrow. A longer-lived queue needs an owned buffer segment or another owner that keeps the bytes live. [Capture fragment](../Colang/Capture.lean) · [Queued callback](../Colang/Callback.lean) · [Capturing Types](https://arxiv.org/abs/2207.03402) · [BytesMut splits](https://docs.rs/bytes/latest/bytes/struct.BytesMut.html#method.split_to)

## A mutable graph with stale worklist entries

Store nodes in an arena and put copyable node keys in a worklist. While processing a key, a traversal can delete another node already in the worklist and insert a replacement. `lookup(read arena, key) -> Option[view Node]` must return empty for the deleted node, even if its slot now contains a perfectly valid replacement. To remove a node with owned fields, `take(edit arena, key) -> Option[Node]` hands the value back to the caller. Versioned slots and GhostCell's separation of permission from references offer two practical precedents for graph libraries. [slotmap](https://docs.rs/slotmap/1.1.1/slotmap/) · [GhostCell](https://plv.mpi-sws.org/rustbelt/ghostcell/)

We tried two policies in Lean. With one slot and two generation values, insert 10, remove it, insert 20, remove it, then try to insert 30. Under wraparound the key for 10 resolves to 30. Under retirement the final insertion cannot use the exhausted slot. Lean proves that a successful insertion resolves to its payload and that, after erasing a live key with retirement, **every sequence of subsequent insertions and erasures on the same table leaves that key invalid**. This holds for arbitrary finite generation bounds and slot counts. [Arena model and proofs](../Colang/Arena.lean)

The cost is fundamental under three assumptions. With a finite set of key values, callers who can keep old keys indefinitely, and an unbounded succession of new occupants, eventually two keys have the same value. A second Lean theorem rules out *any* lookup algorithm that accepts the new key while rejecting every stale one under those assumptions. Retirement spends capacity. Another design could prove that all old keys are gone before allowing reuse. Cross-arena identities, loans into a mutable table, and native traversal are open experiments. [Finite-key theorem](../Colang/Arena.lean)

## Constructing an array of live resources

A server startup routine opens one listening socket per configured address. Opening socket `k` can fail after sockets `0…k−1` are live. A candidate API is `try_collect(addresses, bind) -> Result[Vector[Listener], BindError]`, assuming closing a listener discharges its local obligation infallibly. The vector owns the initialized prefix. If an element fails, this prefix must be cleaned exactly once. Cancellation after a successful bind and before the vector takes custody is a separate exit. Rust's array construction code keeps an initialized-prefix guard for a related case. [Rust array implementation](https://doc.rust-lang.org/stable/src/core/array/mod.rs.html)

We exercised one generic library implementation in Lean. A tagged cursor names the initialized prefix and records whether the temporary owns a handle. Copying the handle's bits to the next slot leaves the temporary responsible. Publishing the new cursor transfers responsibility. In the bad implementation, clearing the temporary before publishing the length loses handle 22 even while its bits are sitting in the array. In the corrected implementation the cleanup sequence is identical before and after the copy. A full array returns the input and retains its old prefix. [Builder model, `push_cuts` and `push_refines`](../Colang/Builder.lean)

On a late failure, cleanup receives the backing store, cursor and temporary. It can suspend with one release in flight. Lean proves that **any completed cleanup returns one receipt per input in cleanup order**, including a staged input. Every valid finite prefix has a complete schedule if the adapter acknowledges each release. The proof assumes that acquisition installs the first owner, the cursor update is atomic with respect to cancellation, only the assigned task operates on the builder, and an acknowledgement means release is terminal. A full startup program still needs a real socket adapter and an owning collection type in the language. [Builder cleanup and completion](../Colang/Builder.lean)

## Completion-based I/O after the caller goes away

A single-shot read accepts a buffer with a stable data address. A possible interface is `submit(buffer) -> Pending | (Error, Buffer)`, followed by `complete(Pending) -> (Result[Count, Error], Buffer)`. A cancel request can race with the original operation. On Linux, the kernel generates separate completions for the cancellation and the target, and their arrival order can vary. The cancel result can even say that the target is already completing. [liburing cancellation semantics](https://github.com/axboe/liburing/blob/master/man/io_uring_cancelation.7) · [tokio-uring buffer requirements](https://docs.rs/tokio-uring/0.5.0/tokio_uring/buf/trait.IoBuf.html)

The reactor must own the buffer before the kernel can access it. A caller who abandons the result transfers its ticket to cleanup. Only processing the target completion returns or releases the buffer. The Lean driver fragment holds the allocation across cancellation and its acknowledgement, then grants access to the initialized prefix on a successful read. A premature free faults when the device writes. The adapter must provide stable addresses and attribute completions correctly. Across operations, both target and cancellation IDs must remain distinguishable, including when a late acknowledgement arrives after another operation starts. [Single-operation driver model](../Colang/Io.lean) · [tokio-uring positional read](https://docs.rs/tokio-uring/0.5.0/tokio_uring/fs/struct.File.html#method.read_at)

The checked reactor now uses one finite table for both obligations. A target completion makes the range available again, while a pending cancellation acknowledgement holds onto the tag. Admission checks the new write range against the ranges of all outstanding device writes. The model admits disjoint subranges of the same allocation and rejects an overlapping request even if its tag is fresh. [Routing proof](../Colang/Reactor.lean) · [Grant proof and both completion orders](../Colang/DeviceGrants.lean)

## Two owned handles to one cursor

On Linux, duplicating a file descriptor creates a new close obligation and shares the underlying open file description. We put `AB` in a file, duplicated its descriptor, sought to 0 through the first and to 1 through the second, then read one byte through each. The results were `B` and end-of-file. Positional reads at 0 and 1 returned `A` and `B`. The operations in this witness were sequential. They exhibit a legal ordering of two workers' seek/read pairs. [Linux `dup`](https://man7.org/linux/man-pages/man2/dup.2.html)

Consequently, a wrapper can promise exactly one close per handle. It needs a separate reason to promise exclusive access to a cursor. Positional reads solve this workload. An API promising atomic seek-and-read would need shared synchronization and control over every handle that can change the cursor. Distinct cleanup tokens alone cannot establish disjoint mutable state or justify a backend alias annotation.

## Native checks

The native scanner and batch indexer measure synchronous header processing. The indexer also checks every output byte under full success, truncated input and exhausted capacity. Retaining arbitrary parsed subframes across asynchronous tasks needs its own measurement. For the graph, compare key and slot sizes and the cost of a lookup under the same stale-key guarantee. For the builder, inspect the hot push loop and the cleanup code shared across element types. The Rust and C++ baselines need the same capacity failures, cancellation points and observable release outcomes. [Scanner](../bench/scanner/RESULTS.md) · [Batch indexer](../bench/pipeline/RESULTS.md) · [Cleanup](../bench/cleanup/RESULTS.md)
