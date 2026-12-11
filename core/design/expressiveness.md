# Systems programs the core has to express

A parser, graph traversal and asynchronous reader all need to keep some state live while another procedure works. The examples below distinguish the rules you can exercise in a Core program from the stronger properties explored by individual Lean models. Start with the span example to see what changing a parameter type buys the caller. [Core specification](../spec/SPEC.md#vc-005) · [Resource library](../std/resource.md) · [Original study and its witnesses](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/design/expressiveness.md)

## A packet parser that can retain work

Imagine parsing a length-prefixed packet in a reusable receive buffer. After checking the header and the payload length, a synchronous helper can read the payload and return its first byte. A helper that queues a closure to read that byte later can return before the read occurs. The buffer might already contain the next packet by the time the closure runs.

The capture model tracks the loans in the closure when it leaves the call. The queued-callback model keeps the parent’s storage read-only until the callback releases its loan. A queue that outlives the buffer needs to acquire an owner for the bytes it retains. [Closure escape witness](../Vive/Capture.lean) · [Queued callback model](../Vive/Callback.lean)

### A query that can see only its slice

The runnable query constructs `[prefix, selector, 8, 13]` and opens a two-word span at position 1. The span contains `[selector, 8]`. The helper uses its first word as a relative index, so `selector = 0` selects that same zero. An earlier helper accepted the entire owner, checked the index against the span’s length and accidentally used the index from the start of the owner. Both reads fit inside the allocation. Only the span read respects the caller’s chosen range. [Span helper](../examples/read-span.vive) · [Whole-owner helper](read-span.vive)

From the repository root with the [Core toolchain](../README.md#try-it), run both helpers on the same input.

<!-- vive:run -->
```sh
cd core
lake exe nativeC reference examples/read-span.vive query 99 0 1 2 0
lake exe nativeC reference design/read-span.vive query 99 0 1 2 0
```

```text
{"status":"ok","result":0}
{"status":"ok","result":99}
```

Change only `99` to `3` and only the second result changes. The final argument selects lookup in the span fixture and selects the missing-base branch in the whole-owner fixture.

`span.open view source start count else refused` checks that the requested interval fits. Refusal leaves `view` vacant. On success, `span.load` indexes relative to the view and `span.len` reports its word count. The caller keeps the backing live and immutable while dependent views exist. The fixture opens a nested view, passes it to the helper and drops both views before disposing of the owner.

Lean proves the bounds condition for projection and that a pure query making relative reads produces the same answer on equal selected words. The native comparison also covers an empty interval, allocation refusal and a fault while a view is live. [Projection proofs](../Vive/Core/Span.lean) · [Read-only trace](../Vive/Memory/Trace.lean) · [Relative read queries](../Vive/Memory/Events.lean) · [Differential check](../bench/read-span/check.py)

## A mutable graph with stale worklist entries

The [linked walk](../examples/chain.vive) marks each visited node before following its successor. The [binary traversal](../bench/native/tree.vive) saves the right child across the recursive call on the left. A shared child and a backedge exercise the visit order. The independent oracle models visited nodes as a set. Node IDs must fit the graph before the program scales them into field offsets. The original arithmetic let `2^62 + 1` wrap to node 1. [Programs and offset proof](../Vive/Programs.lean) · [Native oracle](../bench/native/check.py)

A changing graph has a second problem. Removing a node and placing another node in its slot can make an old worklist key resolve to the replacement. The arena model retires a slot when its generation space is exhausted. Lean proves that erasing a key then leaves it invalid through every later insertion and erasure in that table. Retirement costs capacity. If callers can retain every old key indefinitely, a finite key space cannot identify an unbounded sequence of occupants uniquely. [Arena model and finite-key theorem](../Vive/Arena.lean)

The activation model addresses a separate question about recursion. What if the callee can overwrite the caller’s saved words? A private stack per activation lets the caller recover its saved values after either outcome. The model includes a nested fork, an unbounded-depth theorem, and a source jump that once entered a generated tail stub. [Calling convention](../Vive/Activation.lean) · [Executable witnesses](../Vive/ActivationExamples.lean)

## A callback that keeps mutable state

The callback fixture stores a function tag and an environment index. The dispatcher checks the tag, calls a procedure with the declared input and exit types, and writes its result back into the selected environment. The scaling handler returns 27 then 57. The adding handler uses a separate environment and returns 28 then 31. An index can survive release and point into a later allocation, so a callback that promises to act on the original environment must also retain that allocation’s identity. [Callback fixture](../bench/native/callback.vive) · [Dispatch proof](../Vive/Functions.lean) · [Allocation reuse witness](../Vive/Programs.lean)

## Constructing an array of live resources

If opening listener `k` fails, cleanup must release the first `k` listeners. Cancellation can also arrive just after a bind succeeds, while the new listener is still held in a temporary. The builder model copies the handle bits into the array, then publishes the updated cursor in one step. Publication transfers the cleanup duty from the temporary to the initialized prefix. Clearing the temporary early loses the handle if cancellation intervenes.

The cleanup theorem accounts for one terminal receipt per input, including the staged handle, in cleanup order. Its assumptions include one task controlling the builder, atomic cursor publication with respect to cancellation, and a terminal acknowledgment for each release. A real adapter must establish those assumptions. [Builder model](../Vive/Builder.lean) · [Library-defined phases](protocol-obligations/README.md)

## Completion-based I/O after the caller goes away

After a device accepts a read, it may still write the buffer while cancellation is in flight. The driver model retains the allocation until the **target completion**. The reactor can then reuse the byte range. An outstanding cancellation acknowledgment still reserves the operation tag so a late acknowledgment reaches the right request. The grant model admits concurrent writes to disjoint ranges of one allocation. [Single-read model](../Vive/Io.lean) · [Tag routing](../Vive/Reactor.lean) · [Range ownership and both completion orders](../Vive/DeviceGrants.lean)

## Two owned handles to one cursor

On Linux, duplicated file descriptors carry separate close duties and share the open file description. For a file containing `AB`, seeking to 0 through the first descriptor and to 1 through the second makes successive reads return `B` and end-of-file. Positional reads at offsets 0 and 1 return `A` and `B`. The descriptor’s close duty says who must release the handle. A promise about independent reads also needs a rule for the shared cursor. [Descriptor semantics](https://man7.org/linux/man-pages/man2/dup.2.html) · [Foreign identity study](protocol-obligations/foreign/README.md)

## Native checks

After building Core, run `python3 bench/read-span/check.py` from `core/` for the span cases. Run `python3 bench/native/check.py` for the graph, callback and resource fixtures. The latter compares interpreter and C observations with independent expectations for returned values, custody and receipt order. For timing results, use the original workload reports and their stated input and host conditions. [Native runner](../bench/native/README.md) · [Packet scanner](../bench/scanner/RESULTS.md) · [Batch indexer](../bench/pipeline/RESULTS.md) · [Cleanup study](../bench/cleanup/RESULTS.md)
