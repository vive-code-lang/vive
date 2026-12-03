# Admitting resources into a running scheduler

Two transactions share a mailbox. Can each keep its own pending resource if the reply reaches the other worker? Follow the grant in the Lean model, then trace the delivered word in the native experiment below. The source rule for handing back a pending transaction is in the [resource guide](../../../std/resource.md).

## Account for each grant

The job checker takes formal resource positions. This experiment checks each group against one position, then binds it to a freshly issued identity when the group starts. The first job owns the resource and the other jobs start empty. Each grant also reserves previously unused task IDs. Groups may have different numbers of jobs and use the same mailboxes. [Job checker and renaming theorem](../../../Vive/Transfer.lean) · [Scheduler](../../../Vive/Concurrent.lean)

`each_issued` proves that every identity allocated during any finite checked history occurs once in one place and zero times everywhere else. Admissions can occur between any ordinary scheduler steps, including sends, receives, cancellation, mailbox closure and cleanup completion. The number of issued identities equals the number of admissions, counted independently from the inventories. The raw scheduler still executes each ordinary step. Successful external grants and fresh logical names are assumptions of this model. A resource awaiting cleanup still counts as held. [Lean proof](Admission.lean)

Two controls expose the need for freshness. Reusing a live resource ID puts the same ID in two workers, although both job templates pass local checking. Reusing live task slots overwrites their programs and the raw scheduler reaches its `leakedAtExit` fault. In the accepted two-grant example, two receivers use the same mailbox, one is cancelled, and each resource reaches cleanup and completion once. A separate example cancels the older sender after the younger one starts and leaves the younger sender’s resource intact.

Local checking also admits a single worker that sends to mailbox 5, then waits on mailbox 6. Running that worker any number of times leaves its resource in mailbox 5 and produces no receipt. The accounting theorem holds throughout. A closed protocol needs an additional check that its sends and receives can meet. [Checked stranded program](Admission.lean)

## Native mailbox experiment

Two calls to a Core driver run on pthreads. The first has already acquired a backing allocation and submitted a transaction when the second starts. They have distinct instance IDs, share request number 19 and use the stock one-word FIFO. The checked transaction library compares both fields before releasing the pending owner and making a receipt. The C adapter controls which worker reads next. Each worker records the actual word dequeued, the exported result and the allocation it releases. [Checked driver](route.vive) · [Transaction library](../../../examples/resource/transaction.vive) · [FIFO and allocator fixture](native.c)

| Delivery | Observed result |
| --- | --- |
| Correct recipient | Each worker finishes from its own word. |
| Another live recipient | The checked library returns the original pending owner. The adapter forwards the consumed word to the waiting recipient. |
| Same instance, stale request | The adapter retires the stale word. The owner stays live until the right request arrives. |
| Duplicate after the other owner completed | The adapter retires the duplicate. The second owner still needs its own reply. |
| Second allocation denied | Its call refuses with untouched outputs. The first owner finishes normally. |
| Adapter relabels a reply | Both owners are freed once, but each worker accepts the other transaction’s physical reply. |

All six cases ran in both admission orders with Clang 18 `-O3` and with GCC 13 under ASan/UBSan on the generated C and host. The 24 histories made 48 allocation attempts, granted 44 and freed all 44. Dropping a pending transaction after a mismatched reply fails ordinary checking. Calling the foreign adapter without its explicit module grant also fails.

The model’s receive selects a resource by identity. The native FIFO consumes its next word, and the adapter must preserve or retire that word correctly. The native cases test this boundary directly. They do not establish a refinement of all native schedules or a guarantee that a provider eventually completes. The model uses unbounded logical names. A bounded native allocator must give reused storage a fresh identity or refuse a grant when it cannot do so.

## Trace a delivery

Run the [replay](replay.py) from `core/` on x86-64 Linux with Python 3, the [pinned Lean toolchain](../../../lean-toolchain), `clang-18` and `gcc-13` with ASan/UBSan. It checks the Lean theorem and the two source refusals before running the native cases.

```sh
lake build Vive.Transfer vive nativeC
out=$(mktemp -d)
python3 design/protocol-obligations/dynamic-admission/replay.py --out "$out"
```

For the order `first=7 second=23`, compare the `forward` and `relabel` rows. Both report `output_ids=7,23` and two frees. Forwarding gives `final_wire=7,23`. Relabeling gives `final_wire=23,7`, exposing the wrong physical reply behind each apparently correct receipt. The runner prints 24 histories followed by the output directory, which contains `commands.json` and the generated `drive.c`.
