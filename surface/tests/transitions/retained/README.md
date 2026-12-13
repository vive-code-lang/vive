# Retaining a transaction on refusal

The [current example and replay](../outcomes/README.md) cover the
extra cases and reason checks in this directory. Opening a cursor can
return the original transaction on refusal. The caller must use or
abort it, even if a subsequent scalar check refuses.

## Earlier qualification

The notes and [draft recipes](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/transitions/retained)
below record the original binding experiment.

This is an **experimental implemented** slice, frozen at `163cf63` before lowering. It replaces the ordinary
`open_live` wrapper in the preceding owner-transition client with explicit
Surface acquisition and immediate matching:

```vive
resource Transaction using abort_txn;
sum Opened { Ok(LiveCursor), Err(Transaction) }
open_cursor(take txn:Transaction) -> Opened;
```

Core's checked procedure has one live transaction input and one vacant cursor
output. Success consumes the transaction and produces the cursor. Refusal keeps
the original transaction slot live and the cursor slot vacant. End the old
Surface input binding on **both** edges; bind the selected owner to a fresh arm
name without copying it. This is a transfer into an outcome, not permission to
use the old name after a refusal. An outstanding loan would prevent the take;
this first Surface profile still admits no loans at all.

The arm's actual owner and terminal handler precede any guard or user code.
On refusal the source explicitly aborts the retained transaction. There is no
inferred retry, abort or integer error code. A modeled trap in that arm aborts
once even if abort refuses, leaving caller outputs untouched. On success a trap
belongs to the live cursor's handler, which closes, releases and aborts; it must
not also run the consumed transaction's old handler. Core Fault, native faults,
asynchronous cancellation and remote completion remain outside this contract.

The corpus reuses all twenty literal expectations from `../outcomes/cases.json`
unchanged. Four new literal cases cover a helper trap with a retained transaction,
abort refusal during that trap, zero identity and the upper valid identity.
Seven source edits must reject: abandoning/copying/discarding the retained owner,
using the old input on either path, declaring `edit`, and storing the outcome.
The reference provider and independent C observer remain the preceding corpus's
unchanged controls. Preserve their physical identity and ordered event checks.

Both original compiler strategies must execute the real generated Core path,
then native O0/O2/sanitizers with Clang and GCC. Preserve foreign-module grants,
the cause-discard control and the old source/emission regression controls.
Both Clang and GCC pass all 24 cases: 48 reference/144 native observations per
compiler, seven source refusals, four authority refusals and the cause-discard
control. 120 unit groups pass. The previous fifty library/owner emissions and
both same-output-owner transition emissions remain unchanged. Core tools were
built from `4290d59`; this finite replay is not a general resource proof.

Core's technical director reviewed this source-only lowering against the
published `open_cursor` signature. Query facts establish nominal types and slot
occupancy; stronger physical identity or unchanged-content claims require the
library/provider and actual observations. Ownerless success such as `commit_txn`,
multiple simultaneous owners, returned loans and cancellation remain excluded.
Count the complete source and remaining terminal-policy wrapper before claiming
token savings. Removing one wrapper does not itself establish the 2x gate.


```sh
python3 surface/tests/transitions/outcomes/replay.py --client retained \
  --lake /path/to/lake --cc clang --artifacts /tmp/vive-retained \
  --report /tmp/vive-retained.json
```


Later `--variant retained-guard` uses an ordinary checked wrapper with an explicit
scalar refusal cause, then discards that source pattern payload. Six literal
cases check zero, the upper bound, first invalid value, cleanup refusal and an
inactive error word on success. Each compiler passes 12 reference/36 native
observations. The selected owner must be protected before the guard even when
no scalar binding is used. The initial harness attempt used an unsupported
absolute Core import; correcting it to a relative import changed no oracle.
