# Library-defined resources

Use a `resource` when returning from a procedure must account for an outstanding operation. A caller can transfer a resource, return it, or hand it to a library procedure that settles it. Only the declaring module can pack or unpack it. Implicit disposal is forbidden even when every field is a word. A record containing such a value inherits the obligation. [Core custody rules](../spec/SPEC.md#vc-004)

## Retry the operation that still needs to finish

Suppose a client submits a transaction and receives a reply with the wrong request number. Submitting again could apply the transaction twice. The transaction library gives the client a `Pending` value, which owns the allocation and the original instance and request numbers. Once the client obtains a definitive reply for that exact pair, it gets a `Receipt`. If encoding the response then fails, it retries with the receipt. [Transaction transitions](../examples/resource/transaction.vive) · [Client with both retry paths](../examples/resource/client.vive)

| Call | On success | On ordinary refusal |
| --- | --- | --- |
| `acquire` | Own `Open` for the instance | Acquisition failed before ownership began |
| `submit` | Exchange `Open` for `Pending` | The signature promises `Pending` on this exit too. The example body always succeeds. |
| `reconcile` | Release the backing and own a `Receipt` | Keep `Pending` and obtain a definitive reply for the original pair |
| `project` | Keep the receipt and read both tags | Keep the same receipt and retry encoding |

The example uses words for adapter replies and encoding outcomes. After [setting up Core](../README.md#try-it), run these commands from `core/`. For `query`, the arguments are the instance, request, reply instance, reply request and definitive flag. For `projected`, the last two arguments say whether each encoding attempt succeeds.

```sh
lake exe nativeC reference examples/resource/client.vive query 17 9 17 9 1
lake exe nativeC reference examples/resource/client.vive query 17 9 18 9 1
lake exe nativeC reference examples/resource/client.vive projected 17 73 0 1
```

All three JSON responses have `status` equal to `ok`. The first `result` is `1` because the reply matches. The second is `2` because the first reply names instance 18 and the client reconciles again. The last is request `73`, recovered on the second encoding attempt. From the same directory, run `python3 bench/resource/check.py` with the Core binaries built and a C compiler available. It compares reference and native results, injects allocation failure, and checks receipt privacy and container release. [Checked cases](../bench/resource/check.py)

The library declares the two types used across those retries as follows.

```vive
pub resource Pending backing:owner instance:word request:word
pub opaque record Receipt instance:word request:word
```

A client may drop a receipt because settlement has finished. The library publishes an opaque record, so clients can name the type but only the library can issue a receipt. Clients can still compare and hash them because both fields are structural keys. Given the instance and the current word hash of a receipt, the request number can be recovered. [Structural keys](structural_keys.vive)

Core checks custody while the value is wrapped. The defining module decides which adapter observations justify issuing a receipt. Eventual delivery of a definitive reply, process termination and arbitrary foreign faults are outside the synchronous example’s guarantee. Replacing the two resource declarations with private records produced identical instructions and relocations for the exported function in the recorded study. [Code-size study](../bench/resource/README.md)

## Store resources and account for faults

Moving an item into or out of a vector transfers ownership. Destroying a populated vector requires permission to dispose of its elements. Generic procedures infer which type parameters they may dispose of. To release storage after taking every element, call `vector_release_empty<T>`, `buffer.release_empty` or `slots.release_empty`. If any element remains, the error exit returns the original container with its contents. [Vector and slot examples](../bench/resource/containers.vive)

For a constructor taking two resources, allocate with `slots.init cells 2 ?`. Allocation refusal returns both original owners. Success starts with two vacant cells, so puts at literal indices zero and one succeed and the constructor returns the populated table. The reference and native implementations execute both puts. At a control-flow join, all incoming paths must agree on which cells are vacant. Calls and unknown table changes discard that information. [Two-owner constructor](../bench/resource/fresh-suffix.vive) · [Reference proof](../Vive/Core/VacantSuffixProof.lean)

A fault may unwind a frame only if its remaining values can be disposed of. A callee takes responsibility for arguments transferred to it. If the caller would still own a resource across a faulting call, transfer the obligation explicitly or use an operation with an ordinary error exit. This matters even for a structural comparison or hash whose generated helper has a fault exit. A reflexive comparison succeeds directly. For word tags, use ordinary word comparison. Native cleanup follows the same analysis and omits structural drop helpers for resources and their owning containers. [Disposal analysis](../Vive/Core/Disposal.lean)

## Constructing an object before publishing it

Keep an unfinished object in a nominal resource. Bind `publish_pending<Draft,Result>` to a procedure with signature `take draft:Draft -> result:Result ! draft`. On success it transfers the object to its destination. On refusal it returns the draft with any partial initialization. Bind `discard_pending<Draft>` to a procedure that consumes such a draft on either exit. Core checks both bindings at specialization. [Construction library](construction.vive)

Call `publish_pending` directly to recover the draft. The constructor defines which operations remain valid on it. Call `publish_or_discard` when the caller wants only a finished result. It discards a refused draft and leaves the result vacant. For example, the FFmpeg adapter allocates parameters for a stream group, updates options, then appends the group to the format context. If updating an option fails, the adapter frees the partially initialized group. [Stream group constructors](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/avformat/context/context.vive) · [Failure cases](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/avformat/context/faults.c)

## Synchronous foreign adapters

Wrap a host handle in a resource and give each procedure an explicit ownership contract on both outcomes. The cursor example shows why the error signature matters. [Cursor binding](../examples/resource/cursor.vive) · [Two-cursor client](../examples/resource/read-cursors.vive)

| Call | On success | On ordinary refusal |
| --- | --- | --- |
| `cursor_open` | Own the cursor | Acquisition failed |
| `cursor_next` | Keep the cursor and receive an item | Keep the cursor, including at EOF |
| `cursor_try_destroy` | Cursor consumed | Keep the cursor for retry |
| `cursor_destroy` | Cursor consumed | Cursor consumed, so a second close is impossible |

Another module can wrap the opaque `Cursor` in its own resource. Core rejects attempts by that module to discard a live cursor or extract its handle. The defining module itself can unpack the cursor and lose its raw word. The foreign replay includes a binding that does so and leaks a real file. [Provider trust example](../design/protocol-obligations/foreign/README.md)

The cursor declares bodyless, nongeneric leaves with `extern c proc NAME = SYMBOL` and `in`, `ok` and `err` signatures. Live word inputs pass by value. Initially vacant words get call-local output pointers. The adapter returns a Boolean selecting the exit and initializes the promised outputs for that exit. The wrapper copies back only those outputs. Lean proves that these writes use the original parameter positions in declaration order, exactly once per selected position. ABI correctness, host ownership and return without unwinding are provider obligations. Reference execution and compile-time tabulation reject reachable foreign leaves. [Foreign declaration forms](../spec/SPEC.md#vc-013) · [Output selection proof](../Vive/Core/Foreign/Publication.lean)

To emit C for the two-cursor client, grant authority to the file that declares the leaves. Run from `core/`.

```sh
lake exe nativeC export examples/resource/read-cursors.vive walk_pair vive_walk_pair \
  --trust-foreign-module examples/resource/cursor.vive
```

Repeat the flag for each declaring module. The CLI resolves canonical paths. Granting the client authority leaves imported declarations subject to their own grants. A host supplying a `Program` directly must authenticate the module identities. [Native admission theorem](../Vive/Core/Native.lean) · [Real-file replay](../bench/foreign/check.py)

### Joining an outstanding read

When a host worker owns a file or socket after its start call returns, the caller owes a join. The pending-read binding tracks that obligation with `ReadJob<Phase>`. Its aliases `Reading` and `Cancelling` each store a single handle word. The phase argument occupies no storage. Core distinguishes the full types even inside a record or buffer. The defining module unpacks the old phase and issues the next one. [Read binding](../examples/resource/pending-read.vive) · [Type and call checking](../Vive/Core/Check.lean)

| Call | On success | On ordinary refusal |
| --- | --- | --- |
| `read_start` | Own a `Reading` | Acquisition failed |
| `read_cancel` | Own a `Cancelling` and owe `read_join_cancelling` | Keep the `Reading` and owe `read_join` |
| `read_join` or `read_join_cancelling` | Job consumed, worker has ended, result available | Job consumed, worker has ended |

The two-job client joins the surviving sibling if a start or another join fails. On success it publishes all four result words together. Kind `0` means a byte, `1` means cancellation won before selection, and `2` means EOF. A read already selected can still return a byte or an I/O error after cancellation is acknowledged. [Two-job client](../examples/resource/read-jobs.vive)

From `core/`, run `python3 bench/foreign/check.py` to exercise the file and socket schedules. In one case the Linux adapter moves the descriptor into a Rust thread, selects a Unix socket read, acknowledges cancellation before a byte arrives, then receives that byte during join. Core checks which resource the caller holds. The adapter synchronizes the thread and waits for its exit on both join outcomes. [Worker implementation](../bench/foreign/workers.rs)
