# Transaction and cursor library

This is a controlled transaction/cursor fixture, not a feature-equivalent DefraDB implementation. `Vive/TxnCursor.lean` implements a transaction-scoped cursor using the existing
generic `Language.Rules`, `Language.Runtime`, and preservation theorem. No
transaction or cursor case was added to the compiler. `check.lean` contains
clients in the source IR accepted by `Elaborate.infer`.

Run from `core/`, using the version in `lean-toolchain`:

```sh
lake build Vive.TxnCursor
lake env lean examples/defradb/check.lean
```

The unified frontend also accepts `transaction.vive`, which imports only
`transaction` and passes its owner through a fork and recovery calls. It has no
channel or publication capability. `transaction-retry.vive` and
`transaction-drop-pending.vive` are deliberately rejected. With the unified
frontend built, run `lake env lean examples/defradb/check-text.lean` to check the
textual clients and their repaired positive controls. These text files exercise
the existing settlement adapter; cursor operations remain in the source-IR
fixture above.

`transaction-pending-cancel.vive` submits before polling for cancellation. With
the native backend's ready in-process adapter, `--lost-ack --cancel` must return
`err` while reporting one application and a `finish` receipt. With
`--undelivered --cancel`, it must return `err`, zero applications, and an `abort`
receipt. The ordinary client covers success, lost acknowledgment, undelivered
submission, and cancellation before submission. Run `python3 bench/native/check.py` from `core/` to compare these six generated binaries and flag combinations against the reference and the expected receipts. Unanswered waits are
covered by the reference fixture, not this ready native adapter.

The compiler and library divide the work as follows.

| Compiler | Library |
| --- | --- |
| Check operation input and outcome types | Define the transaction, cursor, and row states |
| Infer state at branch targets | Permit `nextRow` only without an outstanding row |
| Check call/fork partitions and joins | Move the entire transaction/cursor into one child |
| Check every declared exit | Require cursor closure before submission or abandonment |
| Erase abstract state from execution | Define host operations and prove their representation laws |
| Preserve checked states across finite schedules | Preserve pending ownership when no answer arrives |

The cursor lifecycle is:

```text
open transaction --openCursor--> cursor
cursor --nextRow/row--> borrowed row --readRow--> borrowed row
borrowed row --releaseRow--> cursor
cursor --nextRow/end--> cursor --closeCursor--> open transaction
```

The transaction can then submit, reconcile an uncertain submission, or abandon
an unsubmitted attempt. A completed client has exactly one terminal receipt.
Cancellation after submission can return failure to its caller while the
receipt records that the commit applied. A timeout provides no such receipt.

`checked_client` proves this for every finite schedule of a checked client:
one transaction handle or its receipt remains accounted for, and any completed
client has no cursor or borrowed row and a receipt matching the external
application count. This is a safety result, with no eventual-response promise.

The executable fixtures cover successful and empty scans, cancellation before
scanning and while a row is borrowed, delivered and undelivered submissions,
lost acknowledgments, repeated unanswered reconciliation, and eventual
resolution. Ten invalid clients are rejected at their offending source block.
The unchecked retry example applies a delivered operation twice, demonstrating
the consequence that the checked protocol prevents.

## Host adapter boundary

The included adapter scans an immutable list of scalar rows. Its local state
contains actual transaction/cursor/row data, not an abstract protocol phase.
It is a reference implementation, not a DefraDB binding or native cursor ABI.
The generic core and existing native backend are unchanged by this module.

A real host adapter must establish the same representation laws:

- Opening a cursor retains its transaction and a valid snapshot.
- Advancing exposes either one valid borrowed row or end-of-cursor. Row data
  remains valid until release; the adapter cannot advance or close underneath it.
- Reading copies a scalar value into owned storage. This example does not
  export borrowed pointers or model arbitrary document values.
- Release and close discharge their respective resources. Host failures need
  explicit outcome states before these operations can be used as fallible FFI.
- Submission and reconciliation meet `ProtocolLibrary`'s assumptions. In
  particular, a negative reconciliation excludes any later application of the
  same attempt; observer disappearance alone is insufficient.

The current settlement adapter uses `Event.network` as operation availability,
including for local abandonment. Cancellation fixtures supply a ready local
answer; unanswered-reconciliation fixtures supply `none`. A production adapter
should distinguish local cleanup readiness from an actual network response.
