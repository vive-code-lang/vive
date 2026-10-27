# Library-defined resource phases

A library may need to distinguish two states with exactly the same representation. An open cursor and a cursor awaiting close can both contain the same handle. Releasing the handle's backing memory does not show that the close completed. Core needs to know **which instance owes which action**, even when the physical fields stay the same.

## The original frame counterexample

The library declares `pending` and `ready` over the same private owner and word. `acquire` returns `pending`. The client either executes `cleanup` immediately or calls `finish_ready` without a transition to `ready`. Both the reference machine and the generated Linux executable accepted these paths at `a9ae1be` and again at `051e391`. [Library](resource.vive) · [Client](client.vive)

| Input | Outcome | Allocation release receipts | Finalizer marker |
| --- | --- | --- | --- |
| Default | Success | `[0]` | `[]` |
| `--branch-false` | Success | `[0]` | `[73]` |
| `--allocation-fails` | Failure | `[]` | `[]` |

Both successful paths release the allocation exactly once. The second calls a method whose phase precondition the client never met. The marker is an ordinary saved word written only by that method. The earlier elaborator discarded the distinction between names with the same live fields. The built-in transaction has its own phase in the checked context and rejects an attempt to return with an uncertain submission. [Frame elaboration](../../Vive/FrameSyntax.lean) · [Transaction control](../../examples/defradb/transaction-drop-pending.vive)

The current source checker rejects this library before generating code. It names `pending` and `ready` because their live fields are identical. Reordering fields cannot create a different state. The same check applies to a linked in-memory source document. A plain storage frame with one declared state still supports ordinary `cleanup` of its allocation.

To keep a protocol obligation, use an opaque `resource`. The worker library uses `ReadJob<ActiveRead>` and `ReadJob<CancelRequested>` over the same one-word handle. Clients must call a permitted transition or return the job to a caller. These two phases generated the same C as the previous pair of resource declarations. [Worker library](../../examples/resource/pending-read.vive) · [Type equality and call checking](../../Vive/Values/Check.lean)

## Checking the design in Lean

The first experiment uses the existing Core instruction graph and checker. It carries one already acquired protocol instance with a private two-field prefix. A procedure can pass the instance and its backing rows together or keep both while another procedure works on disjoint rows. The rule checks both the split and the join. If a child reactivates an idle resource, the join must preserve the backing for the phase the child actually returns. [Rules and preservation proof](Custody.lean)

The checked example forks a sibling that owns a separate allocation. The concrete success run releases both allocations. The cancellation run releases only the sibling's allocation. A theorem covers every finite schedule on which the example returns. Success gives a modeled settlement receipt for the original instance. Failure returns the same instance pending with no terminal receipt. [Executions and outcome theorem](Custody.lean)

The second experiment submits A, leaves B fresh, and tries to record completion. Core accepts finishing A and rejects finishing B. Running the rejected graph on the raw model records B's ID. The same refusal holds for any phase reached by A whenever B's own rules refuse the operation. On a lost acknowledgement the accepted graph returns A as uncertain and B as fresh. [Two-instance proof](Instances.lean)

These graph experiments use statically identified instances. The custody experiment protects one fixed layout and requires ordinary operations in the holding frame to wait until it is split or settled. A library must justify which phases allow disposal and tie each terminal operation to its actual backing handle and external effect. Block and exit annotations erase from the instruction image. Generalizing this proof over forks to dynamically created instances remains open.

A separate scheduler experiment admits new resource identities between ordinary worker steps and shares the same mailboxes across groups. Lean proves unique custody throughout every finite checked history. A native two-transaction experiment checks what happens when the FIFO delivers a reply to a different worker. [Dynamic admission and reply routing](dynamic-admission/README.md)

For finite groups with one owned resource, a library can separately check whether every enabled internal schedule can finish. A receiver race demonstrates why local ownership alone cannot establish this. [Closed groups and the cost of checking every schedule](closed-jobs/README.md)

For a closed sequential FIFO client, a checked turn bound can certify every return or identify a reachable instruction that stays parked under reliable I/O. The analysis executes the actual Core transitions across branches and allocation failures. [Sequential progress check](fifo-progress/README.md)

Values now accepts opaque `resource` declarations in ordinary package source. The transaction library represents open and pending instances with distinct nominal types. Its native client can return or move an outstanding value, including after a mismatched reply. The checker rejects implicit destruction in generic code and on modeled fault paths. This provides a synchronous source implementation, with transition code in the defining module and external observations supplied by the adapter. [Source rules](../../std/resource.md) · [Generated-code comparison](../../bench/resource/README.md)

The host adapter must also attribute each completion to the operation that issued it. A late reply for a reused slot can otherwise settle the new acquisition. If the same acquisition issues several operations, its generation alone cannot distinguish their replies. Core's I/O and reactor models show how an adapter can match requests and ignore retired tags after a slot is reused. [Completion identity](../../Vive/Io.lean) · [Slot reuse](../../Vive/Reactor.lean)

When two workers return, the caller may need each outcome to know which resource it holds. The existing fork gives one combined success bit. The join study proves when that bit recovers the exact return states, checks the real read-worker signatures and runs a two-bit alternative through the same native scheduler. [Fork outcomes](fork/README.md)

Two disjoint constructors can still compete for the same allocation. A proof over ordinary Values slot operations shows that each failed constructor returns both inputs. With capacity for one pair, the two possible allocation orders produce the same combined success bit and different ownership results. [Two owned inputs](host-pair/README.md)

A separate SQLite study checks a dependency between two native resources. Finishing a statement can return an error and still consume it. The checked library recovers the issuing connection and prevents a caller from closing it early. [Connections and statements](sqlite/README.md)

The two-stream media client holds its writer and packet in one pending value. Lean checks the underlying rule against the Values reference interpreter. Packing two live fields into a separate vacant slot clears both sources and preserves the other slots. Unpacking restores the entire frame and memory. The application binds the actual native writer during receipt. [Record proof](PacketReceipt.lean) · [Two-stream client](../../../ports/ffmpeg/recode/av/README.md)

Ordered vector removal transfers the tail into a local value and exchanges it backward through the suffix. Lean proves that this sequence of reference array operations returns exactly the selected element and preserves the order of every survivor. An invalid index refuses before the tail moves. The theorem holds for any element type, including a record that owns a handle. Its scope is the algorithm over natural indices. Machine control flow, word representation and native field layout have separate checks. [Removal proof](VectorRemove.lean) · [Vector implementation](../../std/owned_vector.vive)

## Reproduce

Run from `core/` with the pinned Lean toolchain. The final command diagnoses the conflicting states in `resource.vive`.

```sh
lake build Vive vive nativeC
lake env lean design/protocol-obligations/Custody.lean
lake env lean design/protocol-obligations/Instances.lean
lake env lean design/protocol-obligations/VectorRemove.lean
.lake/build/bin/vive check design/protocol-obligations/client.vive
```

To reproduce the historical rows, run the following in a checkout of `051e391` after building `nativeC`.

```sh
probe=design/protocol-obligations/client.vive
out=$(mktemp -d)
.lake/build/bin/nativeC "$probe" > "$out/client.c"
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime "$out/client.c" runtime/runtime.c -o "$out/client"
for flag in '' '--branch-false' '--allocation-fails'; do
    .lake/build/bin/nativeC reference "$probe" $flag
    "$out/client" $flag
done
```
