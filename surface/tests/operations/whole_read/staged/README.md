# Explicit stages for a complete read lifecycle

The [typed client](client.vive) supplies zero to `target_first`.
Selective imports forward `late_ack` and `recycle` without new
workers. The [driver](driver.vive.inc) stays inside the issuing module,
where it can inspect the pending identity and backing word for the test.

The checked driver calls `target_first`, `late_ack` and `recycle` separately.
The caller holds the acknowledgement independently of the target call and passes
it explicitly with the retained `LateAck` to the later stage. A stale target
retains `Read<Both>` and the unused acknowledgement. A stale acknowledgement
retains the returned buffer and `LateAck`. Reuse returns the buffer and a new
`Ready`; retirement returns the buffer without that identity. The exact slot
view remains live in every case.

The [frozen expectations](cases.json) observe path, backing contents and live
identity generation before any cleanup. Test-only code inside the provider may
inspect its private fixture records without granting that access to Surface.
Cleanup then submits valid scripted receipts, discharges remaining duties and
releases the one allocation. Allocation denial must preserve output sentinels.
Wrong retirement labeling and a write before receipt validation are separate
type-correct policy controls, not checker soundness failures.

## Run the staged receiver

From the repository root, run the component test or save the complete
Reference and native observations in a fresh directory.

```sh
python3 -m unittest surface.tests.component.test_operation_forwarding
CC=clang CFLAGS=-O2 python3 surface/tests/operations/whole_read/staged/check.py \
  --artifacts "$(mktemp -d)"
```

Each run matches 24 Reference and 48 native histories across the original
eight cases and both policy changes. Native runs cover successful and
denied allocation. Both Core admission and native export reject missing
acknowledgements, recycling too early and merging the two recycle exits.

## Earlier qualification

Use the [earlier driver and units](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/whole_read/staged)
with the revisions in the original reports.

The independent hand-Core driver qualified at
`e9a4ddda`; three separately generated private Surface forwarding units qualified
at `c9c6c975`. The second route uses actual normal CLI check, API, context and
emission commands. Its public-provider query happens before fixture observers
are appended, so private receipt issuers never become Surface authority.

Each route retains eight Reference observations and 48 native observations:
Clang `-O0`, `-O2`, and fatal ASan/UBSan, with ordinary and denied allocation.
Two admitted policy controls produce 16 Reference and 48 native observations.
Missing acknowledgement, premature frame merging and recycling a `LateAck`
are each rejected by Core checking and native export. Both routes produce the
same observations; the [Core report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/staged-whole-read-core.json)
and [Surface-unit report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/staged-whole-read-surface-units.json)
preserve their original source/tool revisions.

After incoming Core checker and native changes, both routes were rebuilt and
rerun at `3ac27ee9`. Every normalized command and observation matched; only
revision pins changed. The [lossless replay](../../../../../docs/research/results/operation-stages-reconciled.json)
also retains the eleven normal nested receivers and the original whole-source
refusals. Core's independently authored
[four-continuation client](../../../../../core/bench/resource/read-continuations/README.md)
passes a separate 20 ordinary/20 denied-input matrix locally, including live
handler-entry observations and machine call-custody witnesses.
