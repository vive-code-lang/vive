# Transaction and cursor library

A caller can receive a cancellation error after its transaction has already
applied. Run the settlement example to see how a receipt records the outcome.
Then use the Lean cursor example to check who owns a transaction while a
row is borrowed. Both use controlled adapters. For database integration,
see the [DefraDB port](https://github.com/vive-code-lang/defradb).

## Read the receipt after cancellation

Use the [pinned Lean toolchain](../../README.md#try-it). From the repository
root, submit a transaction, lose its acknowledgment, then request cancellation.

<!-- vive:run -->
```sh
cd core
lake exe vive run examples/defradb/transaction-pending-cancel.vive --lost-ack --cancel
```

```json
{"transaction":{"receipts":[{"id":17,"action":"finish"}],"applied":1},"status":"err","rows":[]}
```

Stay in `core/` for the rest of the guide. To see what happens when the
submission never reaches the adapter, change the delivery flag.

```sh
lake exe vive run examples/defradb/transaction-pending-cancel.vive --undelivered --cancel
```

| When cancellation arrives | `status` | `transaction.applied` | `transaction.receipts` |
| --- | --- | --- | --- |
| Submission delivered, acknowledgment lost | `err` | 1 | `[{"id":17,"action":"finish"}]` |
| Submission undelivered | `err` | 0 | `[{"id":17,"action":"abort"}]` |

In the [client](transaction-pending-cancel.vive), the `cancelled` block calls
`resolve` with the pending transaction. Both exits jump to `failed`, so
`status` tells the caller it was cancelled. Inside `resolve`, reconciliation
determines which receipt to issue. Both commands exit 0 because execution
reached the declared error return.

The [ordinary client](transaction.vive) passes a transaction through a fork
and recovery calls. The checker rejects [resubmission](transaction-retry.vive)
and [returning while settlement is pending](transaction-drop-pending.vive).
Run `lake env lean examples/defradb/check-text.lean` after building `vive`
to check these clients and their repairs. For the ready in-process native
adapter, the [native differential suite](../../bench/native/README.md) also
compares the generated binaries and their receipts to reference execution.

## Follow a row through a cursor

The [cursor library](../../Vive/TxnCursor.lean) models a snapshot of scalar
rows in Lean. The [test clients](check.lean) use the generic source IR.
The `.vive` examples above exercise the separate text interface for settlement.

```sh
lake build Vive.TxnCursor
lake env lean examples/defradb/check.lean
```

The second command exits 0 when its assertions pass. The successful scan
copies the values 7 and 11, closes the cursor, and receives a finish receipt
for transaction 17. If cancellation arrives during the first borrow, the
client copies 7, releases the row, closes the cursor and aborts.

| Operation | What the client holds afterward |
| --- | --- |
| `openCursor` | A cursor with the transaction and snapshot. |
| `nextRow` returns a row | One borrowed row. `readRow` copies the scalar and leaves the borrow live. |
| `releaseRow` | The cursor, ready to advance or close. |
| `nextRow` reaches the end | The cursor, ready to close. This includes an empty snapshot. |
| `closeCursor` | The transaction, ready for submission or abandonment. |

The library declares the transition rules and proves that its runtime data
represents these states. The compiler infers the state at each block, checks
the partition at a fork, and checks both exits. The fixture rejects ten
invalid clients, including a second advance with a live row and a retry of
an uncertain submission. Running that retry without checking produces two
applications after a lost acknowledgment.

The `checked_client` theorem accounts for one handle or its receipt at every
finite schedule prefix. Completed clients have released their cursor and row,
and their receipt agrees with the external application count. A reconciliation
that receives no answer keeps the handle pending. The fixture repeats the
timeout 100 times, then verifies the receipt when a definite answer arrives.

## Host adapter boundary

A database adapter must establish the representation laws used in the
[Lean model](../../Vive/TxnCursor.lean).

- Keep the transaction and a valid snapshot while its cursor is open. Keep each row valid until release, and advance or close only after release.
- Account for the remaining handle on each failure of a foreign read, release or close. The fixture copies a scalar into owned storage. A host exposing borrowed document data must define its validity interval.
- Accept a negative reconciliation only when it excludes a later application of the same attempt. A missing reply leaves the attempt pending.

The model uses `Event.network` for operation readiness, including local
abandonment. Cancellation supplies a ready local answer. Unanswered
reconciliation supplies `none`. A host with separate local cleanup and
network operations must model their readiness independently.
