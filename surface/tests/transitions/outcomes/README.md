# Immediately matched owner transitions

This is an **experimental implemented** Surface slice. It reuses existing named-sum
syntax for an ephemeral private Core-call result:

```vive
sum Closed { Ok(HeldCursor), Err(HeldCursor,Code) }
close_cursor(take live:LiveCursor,outcome:Mode) -> Closed;
```

The call consumes the old Surface binding and is matched immediately. Each
ordinary arm has at most one opaque owner and one scalar cause. The actual Core
exit selects the arm, including error zero. Returned owner occupancy and exact
nominal types come from the checked Core interface. Bind that owner and select
its terminal trap handler **before** checking a returned scalar domain or
running user code. The original live cursor cannot be used afterward.

This first fixture covers a LiveCursor-to-HeldCursor transition with the same
holder output present on both exits. An eventual broader transfer profile must
also test differing returned slots and retained input slots explicitly. Do not
claim those extensions from this one fixture. No owning outcome may be copied,
stored, passed to a helper, returned by a Surface body or exported publicly.
Borrowed/anchored values, multiple simultaneous owners, nested payloads and
cancellation remain separate work. Complete generated Core must still admit.

`library.vive` is ordinary checked glue, and its complete source counts in any
authoring comparison. `open_live` preserves begin/open/rollback-refusal classes.
`finish_held` releases the held cursor and then consumes its returned transaction
on both release outcomes; its bits retain independent release and abort refusals.
`finish_live` first closes the live cursor and is used only on modeled trap edges
by this client. It records cleanup-step failures rather than transporting the
close payload; these trap edges publish no ordinary result. The normal source
path always preserves the precise close code, including zero, alongside cleanup
flags. No handler or disposal effect is inferred from an operation's name.

The independent literal cases include a trap immediately after either close
arm, error zero, an out-of-domain close payload, release/abort refusals, and a
trap before close. They must observe exactly one release before one abort,
unchanged caller outputs on traps and no use of the old cursor. The real
published Core library, checked reference model and instrumented native provider
remain distinct evidence. A provider's physical-handle promise is trusted and
observed; declaration metadata alone cannot prove it.

Core and its technical director reviewed this bounded shape before lowering.
It needs no new Core instruction. The selected terminal handler must itself
admit with exactly the returned owner, on both handler outcomes. Preserve all
current copyable-outcome and single-owner rejection controls while adding this
new direct-match case.

Both Clang and GCC pass the frozen 20 cases under inline/shared emission:
40 reference and 120 native observations per compiler, O0/O2/sanitizers, eight
source refusals and four host-grant refusals. A later source edit discards the
zero close cause while preserving cleanup; the independent oracle detects it.
115 unit groups pass, including incompatible metadata and both exit masks.

Later layout holdouts reverse the sum's declaration order and put the scalar
before the owner in the error payload. Each reuses seven original literal cases
and passes 14 reference/42 native observations with Clang. These are additional
postimplementation checks, not part of the original frozen source corpus.
Select them with `--variant reversed` or `--variant scalar-first`.

```sh
python3 surface/tests/transitions/outcomes/replay.py --lake /path/to/lake \
  --cc clang --artifacts /tmp/vive-owner-outcomes --report /tmp/vive-owner-outcomes.json
```

Qualification retains the actual Core build and compiler revisions. A later
Core merge must be rebuilt and replayed before receiving a new result claim.
