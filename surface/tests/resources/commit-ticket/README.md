# A ticket is not a rollback promise

This source and literal case corpus were frozen at `893aebb` **before their provider
and replay harness**. They compose existing S-OWNER-002 transitions and S-OWNER-004 private
helpers; no new parser or Core feature is proposed. Both inline/shared paths now pass actual Core reference execution and Clang/GCC
native O0/O2/sanitizers against the unchanged twenty-case oracle.

The deterministic protocol is deliberately different from a closeable file:

- Before submission, the transaction can be aborted.
- Submission consumes that owner and produces a local tracking ticket on both
  success and uncertain outcome. An ordinary error, including zero, does not
  assert that the external operation failed or was rolled back.
- The caller may explicitly resolve an uncertain outcome once. A known success
  never polls again. Neither path retries submission.
- Releasing the ticket consumes local tracking custody, even on a release error.
  It cannot undo the external operation. A modeled trap after submission must
  release the ticket, never abort the old transaction.
- The library explicitly combines operation uncertainty and release error.
  Simultaneous zero/nonzero causes remain distinguishable. Trap outputs remain
  untouched, even when local release also reports an ordinary error.

`observe` receives the same ticket through a private `edit` formal. It may poll
and check a scalar; it neither consumes the ticket nor infers a retry. Its caller
selects release after normal return or a modeled Surface trap. The old transaction
binding ends at submission and cannot be reused after either ordinary exit.

The independent native observer must track distinct transaction/ticket identities,
exact event order, submission/poll counts, abort/release counts, local liveness
and external completion state. Two cases intentionally return the same `Unknown(0)`
while the external operation is committed in one and not committed in the other.
Neither source outcome nor custody metadata can disambiguate that fact.

The reference provider models configured ordinary outcomes; the C observer models
protocol events and external state independently. This is a controlled protocol
experiment, **not a real database, network completion or distributed recovery
proof**. Crash persistence, reconnect, timeout, cancellation and retry safety are
not implemented by these fixtures. A runtime fault remains outside modeled
Surface-trap cleanup. Source expectations and provider observations must not be
changed to accommodate a compiler result.

Submission attempt, external commitment and acknowledgement are distinct trace
events. A completed external effect followed by an uncertain response must remain
visible after local release. The modeled unknown result is not a negative
acknowledgement about external completion. Frozen cases include no acknowledgement
with a committed effect, error zero, cleanup refusal, checked payload boundaries,
pre-submit abort and post-submit release. Source refusal edits cover consumption,
copying, reuse of the old transaction and use after ticket release.

## Replay and evidence

Each compiler passes 40 reference and 120 native observations, five source
refusals and four missing/wrong foreign-grant refusals. Two deliberately incorrect
variants are detected: an admitted source edit discards uncertainty despite
correct cleanup, and a provider edit resets external state while preserving the
whole local outcome and event trace. Neither local custody nor a pass flag alone
is sufficient evidence.

```sh
python3 surface/tests/resources/commit-ticket/replay.py --lake /path/to/lake \
  --cc clang --artifacts /tmp/vive-ticket-clang --report /tmp/vive-ticket-clang.json
```

Repeat with GCC and a fresh artifact directory. The first harness attempt passed
all behavior cases but reused the same filename for the mutated observer and
emitted C in the final control. Separate filenames fixed that harness error; full
replays then passed without changing source or literal expectations. Actual Git
and tool-build provenance belongs in the retained reports. These checks add no
new language semantics or general native proof.

[Retained observations](../../../../docs/spec/results/surface-commit-ticket.json)
are joined to every literal case, profile and refusal in the unit evidence check.

The begin operation accepts an ordinary reusable scalar key. Local custody does
not establish global at-most-once submission or prevent a different transaction
from reusing that key. Any deduplication or issuance guarantee requires its own
provider protocol and independent tests.
