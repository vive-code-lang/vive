# Library-defined resource phases

Use a Core `resource` when an operation leaves the caller responsible for a specific handle. Give each phase its own type and spell out who holds the handle on **both** exits. The checker follows the value through calls and rejects implicit disposal, including on a modeled fault path. Only the defining module can unpack the handle. That module and its adapter must establish what happened outside the program. [Source rules](../../std/resource.md) · [Core resource protocol rule](../../spec/SPEC.md#vc-011)

## Trace one cancellation

A read worker can still own a socket after it acknowledges a cancellation request. The [worker library](../../examples/resource/pending-read.vive) expresses this with two types over a single word. Its transition signature is

```text
pub proc read_cancel in reading:Reading cancelling?:Cancelling ok cancelling err reading
```

| Exit | What the caller holds | How to finish |
| --- | --- | --- |
| `ok` | `Cancelling` (`ReadJob<CancelRequested>`) | Call `read_join_cancelling`. A read already selected by the worker may still return a byte. |
| `err` | The original `Reading` (`ReadJob<ActiveRead>`) | Call `read_join`. The worker may still be reading. |

Both joins consume the job even on error. The Linux adapter waits for the worker to exit before returning. The phase parameter occupies no field, and the two specializations produced the same C as the earlier pair of separate resource declarations. Follow the second job through a failed start or join in the [two-job client](../../examples/resource/read-jobs.vive). See the [worker schedules](../../std/resource.md#joining-an-outstanding-read) for the native replay and the [checker](../../Vive/Core/Check.lean) for the type rule.

## Choose a protocol study

Each study asks about a particular failure path. Its guide identifies the model, the native fixture where one exists, and the observations that distinguish the outcomes.

| Design question | Start here |
| --- | --- |
| An operation reported failure. Who still owns the handle? | [Retaining and consuming close](foreign/README.md) checks the actual descriptor. [Regolith](regolith/README.md) distinguishes closing a cursor from releasing its transaction. [SQLite](sqlite/README.md) recovers the issuing connection after the last statement is finalized. |
| Could retrying repeat an external effect? | [Commit tickets](commit-ticket/README.md) keep an uncertain journal write available for reconciliation. [Pending close](pending-close/README.md) transfers a submitted request after cancellation. |
| Which operation does a reply settle? | The [nominal roles study](commit-ticket/roles/README.md) detects argument swaps at typed calls. [Dynamic admission](dynamic-admission/README.md) admits fresh identities between scheduler steps and tests a misrouted reply. [I/O tags](../../Vive/Io.lean) and [slot reuse](../../Vive/Reactor.lean) model late completions. |
| What ownership facts survive a join? | [Fork outcomes](fork/README.md) tests whether one success bit identifies both returned states. [Two owned inputs](host-pair/README.md) shows how allocation order changes those states. |
| Can an admitted program wait forever? | Start with the [single FIFO](fifo-wait/README.md), then the [bounded FIFO checker](fifo-progress/README.md) and [finite worker groups](closed-jobs/README.md). Each checker makes different assumptions about the workers and their possible schedules. |

## Checking the design in Lean

Choose the proof by the operation you are changing. These are models of particular Core operations and schedules. External effects require evidence from the adapter that performs them.

| File | What the theorem establishes |
| --- | --- |
| [Custody.lean](Custody.lean) | A split keeps one statically identified resource with its private two-field backing. A join must recover the backing for the phase the child actually returns. On every finite returning schedule of the example, success settles the original instance and cancellation returns it pending. The `normal_execution` and `cancellation_execution` witnesses each release the sibling allocation. |
| [Instances.lean](Instances.lean) | Submitting A cannot authorize finishing fresh B. Executing the rejected graph on the raw model records B’s ID. A lost acknowledgement leaves A uncertain and B fresh. |
| [PacketReceipt.lean](PacketReceipt.lean) | Packing a writer and packet into a vacant slot clears their source slots and preserves the other slots. Unpacking restores the frame and memory in the reference executor. The [media client](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/recode/av/README.md) supplies the native writer. |
| [VectorRemove.lean](VectorRemove.lean) | Exchanging the tail backward through the suffix returns the selected element and preserves survivor order for arbitrary element types. An invalid index refuses before moving the tail. This theorem uses natural indices in the reference array algorithm. [Vector source](../../std/owned_vector.vive) |

The custody proof fixes the layout and permits ordinary operations on the holding frame after splitting or settlement. Block and exit annotations erase from the instruction image. The [dynamic admission proof](dynamic-admission/README.md) establishes unique custody in its own scheduler model. Generalizing the fixed-layout split/join proof to dynamically created instances remains open. The [transaction library](../../examples/resource/transaction.vive) is a synchronous source implementation with a separately checked [generated-code comparison](../../bench/resource/README.md).

## The original frame counterexample

The [frame library](resource.vive) declared `pending` and `ready` with identical live fields. After `acquire` returned `pending`, the [client](client.vive) could discard the allocation or call `finish_ready` without entering `ready`. Both the reference machine and the generated Linux executable accepted these paths at `a9ae1be` and again at [`051e391`](https://github.com/vive-code-lang/vive/tree/051e391b4098a276e6cff090e777c8c8b8c4e9ea/core/design/protocol-obligations).

| Input | Outcome | Allocation release receipts | Finalizer marker |
| --- | --- | --- | --- |
| Default | Success | `[0]` | `[]` |
| `--branch-false` | Success | `[0]` | `[73]` |
| `--allocation-fails` | Failure | `[]` | `[]` |

The allocation receipt is identical on both successful paths. Only `finish_ready` writes the marker `73`. The earlier elaborator kept the set of fields and lost the distinction between phases. The [current frame elaborator](../../Vive/FrameSyntax.lean) rejects duplicate sets, including reordered fields and linked in-memory documents. Ordinary cleanup still applies to a single-state storage frame. The [built-in transaction](../../examples/defradb/transaction-drop-pending.vive) tracks its phase in the checked context and rejects a return with an uncertain submission.

## Reproduce

Work from `core/` with the [pinned toolchain](../../README.md#try-it). The read client should type-check, and each Lean file should elaborate successfully.

```sh
lake build vive Vive.System Vive.Frame Vive.ProtocolLibrary Vive.Core.Reference.Operations Vive.Core.IndexedBuffer
.lake/build/bin/vive check examples/resource/read-jobs.vive
lake env lean design/protocol-obligations/Custody.lean
lake env lean design/protocol-obligations/Instances.lean
lake env lean design/protocol-obligations/PacketReceipt.lean
lake env lean design/protocol-obligations/VectorRemove.lean
```

The historical client is a rejection test on current Core. Expect exit status 1. The diagnostic points to the frame in [resource.vive](resource.vive) and names `pending` and `ready`, which have the same live fields.

```sh
.lake/build/bin/vive check design/protocol-obligations/client.vive
```

For the three recorded rows, use `core/` in a separate Linux checkout at `051e391` with its pinned Lean toolchain, Clang and pthreads. Compare the reference and native observations for each flag.

```sh
lake build nativeC
probe=design/protocol-obligations/client.vive
out=$(mktemp -d)
.lake/build/bin/nativeC "$probe" > "$out/client.c"
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime "$out/client.c" runtime/runtime.c -o "$out/client"
for flag in '' '--branch-false' '--allocation-fails'; do
    .lake/build/bin/nativeC reference "$probe" $flag
    "$out/client" $flag
done
```
