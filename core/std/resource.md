# Library-defined resources

Use a resource for a value that must be settled or transferred explicitly. Declare an unsettled value as `resource Pending backing:owner instance:word request:word`. Only the defining module can pack or unpack it. Its public procedures can create it, move it, or return it on either ordinary outcome. An opaque resource has no implicit disposer, even when all its fields are words. An ordinary record containing a resource carries the same obligation.

The transaction library defines `Open`, `Pending` and a discardable `Receipt`. Submission transfers the backing allocation and both tags into `Pending`. A definitive applied reply carrying the original instance and request yields a receipt for that pair. An unknown reply or a mismatched tag returns `Pending`. `Receipt` is a private ordinary record. Clients can discard it. Only the library can pack or unpack it. [Transaction library](../examples/resource/transaction.vive)

Clients can still compare and hash a receipt because both fields are structural keys. With the current word hash, knowing the instance and the hash of a genuine receipt is enough to recover the request number. The privacy rule protects issuance. Applications can observe both tags. [Structural-key implementation](structural_keys.vive)

Response projection starts from a `Receipt`. `project` returns the instance and request when the response can be encoded. Both its success and error edges give the receipt back to the caller. The client can retry the response using that receipt, without submitting another transaction. In this example words stand in for adapter replies and encoding outcomes. [Client](../examples/resource/client.vive)

Generic procedures infer which type parameters they might dispose. Moving an item into or out of a vector needs no disposal permission. Destroying the vector with its elements still inside requires that permission for the element type. `vector_release_empty<T>`, `buffer.release_empty` and `slots.release_empty` consume only empty storage. Their error edge returns the original container and its contents. [Vector and indexed example](../bench/resource/containers.vive)

A library can move several values into fresh storage using ordinary instructions. A successful `slots.init cells 2 ?` leaves both cells vacant. Subsequent puts at literal indices zero and one can therefore have only a success outcome. The checker can admit a constructor whose allocation refusal returns both original owners and whose success returns their table. The reference and native implementations still execute the individual puts. Incoming paths at a join must agree on the vacancy fact. A call or an unknown change to the table discards it. [Source and failure cases](../bench/resource/fresh-suffix.vive) · [Reference-machine proof](../Vive/Core/VacantSuffixProof.lean)

The checker also follows fault edges through the call graph. A fault can unwind an owning frame only when its remaining values can be disposed. Arguments transferred to a faulting callee are checked in that callee. A caller holding an unsettled value across a call that can fault must transfer the obligation explicitly or choose an ordinary error path. The native compiler uses the same fault analysis for cleanup. It emits no structural drop helper for a resource or a container that owns one. [Disposal analysis and checked lemmas](../Vive/Core/Disposal.lean)

Fault analysis is conservative for compiler-derived key operations. A reflexive comparison goes directly to its success edge. Other structural key comparisons and hashing may call generated helpers with fault exits. Use the ordinary word comparison for scalar tags. In this transaction example the resource rule added no instructions to the compiled function. [Code size comparison](../bench/resource/README.md)

The defining module has authority to unpack a resource. It must establish that its transition bodies and adapter observations justify a terminal result. The compiler enforces custody while the value is wrapped. The example covers synchronous Vive control flow. Process termination, arbitrary foreign faults, and the eventual availability of a definitive reply are outside that guarantee.

Run `lake exe nativeC reference examples/resource/client.vive query 17 9 17 9 1` from `core/`. Changing the reply's instance from `17` to `18` changes the result from `1` to `2`, showing that the client needed to reconcile again. `lake exe nativeC reference examples/resource/client.vive projected 17 73 0 1` returns request `73` after the first projection fails. Run `python3 bench/resource/check.py` to exercise both retry paths, receipt privacy and container release.

## Constructing an object before publishing it

Keep a fresh object in a nominal `resource` until every step needed to expose it has succeeded. Bind `publish_pending<Draft,Result>` to a procedure with signature `take draft:Draft -> result:Result ! draft`. It transfers the object into its destination on success. On ordinary refusal the caller receives the draft, including any partially initialized fields. Bind `discard_pending<Draft>` to a procedure that consumes any such draft on either exit. Core checks the two bindings at specialization. [Construction library](construction.vive)

Call `publish_or_discard` if the caller needs only the finished result. It disposes of the draft on refusal and leaves the result vacant. Call `publish_pending` directly if the caller needs to recover the draft. The constructor defines which operations are valid on a recovered draft. For example, an FFmpeg stream group owns its allocated parameter before it enters the format context's group list. A refused option update frees the partially initialized group. The adapter appends the group only after the update succeeds. [FFmpeg constructors](../../ports/ffmpeg/avformat/context/context.vive) · [Allocation failures](../../ports/ffmpeg/avformat/context/faults.c)

## Synchronous foreign adapters

A defining module may wrap a host handle in an ordinary `resource`. The [cursor library](../examples/resource/cursor.vive) uses private foreign procedures to open, read and close a handle. The [client](../examples/resource/read-cursors.vive) keeps two cursors live at once. A refused `cursor_try_destroy` returns a usable cursor. `cursor_destroy` consumes the cursor on both outcomes, so an error from that operation cannot trigger a second close.

A separate application module can wrap the opaque `Cursor` in its own resource. The checker rejects both discarding a retained cursor and unpacking its private handle there. A deliberately lossy procedure inside the trusted binding can still discard the raw word and leave a real file open. [Reader and native replay](../design/protocol-obligations/foreign/README.md)

A foreign declaration uses `private foreign trusted nounwind proc NAME c SYMBOL` and the usual `in`, `ok` and `err` signatures. It has no body or type parameters. Live word inputs pass by value. The adapter receives a pointer for each initially vacant word and initializes the outputs promised on the selected exit. The compiler copies only those outputs back. The host is responsible for ABI correctness, ownership effects and the promise that control returns without foreign unwinding. Reference execution and compile-time tabulation reject reachable foreign leaves.

The checker and the native wrapper use the same rule to select live outputs on each exit. Lean proves that the wrapper’s writes use the original parameter positions, in declaration order, with each selected position written exactly once. [Output selection proof](../Vive/Core/Foreign.lean)

Native export requires the embedding host to choose the declaring file explicitly. From `core/`, use:

```sh
lake exe nativeC export examples/resource/read-cursors.vive walk_pair vive_walk_pair \
  --trust-foreign-module examples/resource/cursor.vive
```

The flag can be repeated. The CLI resolves canonical file paths. A grant to a client does not extend to its imports. A host that supplies a `Program` directly must authenticate the module identities it provides. [Native admission theorem](../Vive/Core/Native.lean) · [Real-file replay](../bench/foreign/check.py)

### Joining an outstanding read

A worker can own a file or socket after the foreign procedure that started it returns. The [pending-read library](../examples/resource/pending-read.vive) represents the caller's obligation to join as a `Reading` resource. An accepted cancellation request changes it to `Cancelling`. A refused request returns the original `Reading`. Neither state has an implicit disposer.

`Reading` and `Cancelling` are aliases for `ReadJob<ActiveRead>` and `ReadJob<CancelRequested>`. Both contain a single handle word. The phase parameter has no stored field. Core checks the full type, including its arguments nested in a record or buffer. A call expecting a reading job cannot consume a cancelling job. The defining module unpacks the old phase and issues the new one. [Type equality and call checking](../Vive/Core/Check.lean)

| Operation | Success | Ordinary error |
| --- | --- | --- |
| `read_start` | Gives the caller a `Reading` | No job acquired |
| `read_cancel` | Transfers the job into `Cancelling` | Returns the same `Reading` |
| `read_join` or `read_join_cancelling` | Consumes the job and returns the worker's result | Consumes the job after the worker has ended |

The [two-job client](../examples/resource/read-jobs.vive) joins any surviving sibling when a start or another join fails. It publishes all four result words together. The adapter returns kind 0 for a byte, 1 for cancellation that won before the read was selected, and 2 for EOF. A selected read can still return its byte or an I/O error after the caller receives a cancellation acknowledgment.

The [Linux adapter](../bench/foreign/workers.rs) moves the descriptor into a Rust thread. One test selects a Unix socket read, acknowledges cancellation while no byte is available, and supplies the byte during join. The compiler checks which resource the Vive caller holds. The adapter supplies the thread synchronization and must wait for the worker to exit even on a join error. Run `python3 bench/foreign/check.py` from `core/` to exercise the file and socket schedules.
