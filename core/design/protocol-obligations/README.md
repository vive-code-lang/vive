# Library-defined resource phases

A library may need to distinguish two states with exactly the same representation. An open cursor and a cursor awaiting close can both contain the same handle. Releasing the handle's backing memory does not show that the close completed. Core needs to know **which instance owes which action**, even when the physical fields stay the same.

## What the source compiler accepts

The library declares `pending` and `ready` over the same private owner and word. `acquire` returns `pending`. The client either executes `cleanup` immediately or calls `finish_ready` without a transition to `ready`. On `a9ae1be` the raw machine and generated Linux executable both accepted these paths. [Library](resource.vive) · [Client](client.vive)

| Input | Outcome | Allocation release receipts | Finalizer marker |
| --- | --- | --- | --- |
| Default | Success | `[0]` | `[]` |
| `--branch-false` | Success | `[0]` | `[73]` |
| `--allocation-fails` | Failure | `[]` | `[]` |

Both successful paths release the allocation exactly once. The second calls a method whose phase precondition the client never met. The marker is an ordinary saved word written only by that method. The current source elaborator translates a named frame state to its live fields. The built-in transaction has its own phase in the checked context and rejects an attempt to return with an uncertain submission. [Frame elaboration](../../Vive/FrameSyntax.lean) · [Transaction control](../../examples/defradb/transaction-drop-pending.vive)

## Checking the design in Lean

The first experiment uses the existing Core instruction graph and checker. It carries one already acquired protocol instance with a private two-field prefix. A procedure can pass the instance and its backing rows together or keep both while another procedure works on disjoint rows. The rule checks both the split and the join. If a child reactivates an idle resource, the join must preserve the backing for the phase the child actually returns. [Rules and preservation proof](Custody.lean)

The checked example forks a sibling that owns a separate allocation. The concrete success run releases both allocations. The cancellation run releases only the sibling's allocation. A theorem covers every finite schedule on which the example returns. Success gives a modeled settlement receipt for the original instance. Failure returns the same instance pending with no terminal receipt. [Executions and outcome theorem](Custody.lean)

The second experiment submits A, leaves B fresh, and tries to record completion. Core accepts finishing A and rejects finishing B. Running the rejected graph on the raw model records B's ID. The same refusal holds for any phase reached by A whenever B's own rules refuse the operation. On a lost acknowledgement the accepted graph returns A as uncertain and B as fresh. [Two-instance proof](Instances.lean)

These graph experiments use statically identified instances. The custody experiment protects one fixed layout and requires ordinary operations in the holding frame to wait until it is split or settled. A library must justify which phases allow disposal and tie each terminal operation to its actual backing handle and external effect. Block and exit annotations erase from the instruction image. Generalizing this proof over forks to dynamically created instances remains open.

Values now accepts opaque `resource` declarations in ordinary package source. The transaction library represents open and pending instances with distinct nominal types. Its native client can return or move an outstanding value, including after a mismatched reply. The checker rejects implicit destruction in generic code and on modeled fault paths. This provides a synchronous source implementation, with transition code in the defining module and external observations supplied by the adapter. [Source rules](../../std/resource.md) · [Generated-code comparison](../../bench/resource/README.md)

The host adapter must also attribute each completion to the operation that issued it. A late reply for a reused slot can otherwise settle the new acquisition. If the same acquisition issues several operations, its generation alone cannot distinguish their replies. Core's I/O and reactor models show how an adapter can match requests and ignore retired tags after a slot is reused. [Completion identity](../../Vive/Io.lean) · [Slot reuse](../../Vive/Reactor.lean)

## Reproduce

Run from `core/` using the pinned Lean toolchain and Clang.

```sh
lake build Vive nativeC
lake env lean design/protocol-obligations/Custody.lean
lake env lean design/protocol-obligations/Instances.lean
probe=design/protocol-obligations/client.vive
out=$(mktemp -d)
.lake/build/bin/nativeC "$probe" > "$out/client.c"
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime "$out/client.c" runtime/runtime.c -o "$out/client"
for flag in '' '--branch-false' '--allocation-fails'; do
    .lake/build/bin/nativeC reference "$probe" $flag
    "$out/client" $flag
done
```
