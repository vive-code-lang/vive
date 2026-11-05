# Explicit stages for a complete read lifecycle

This follow-up preserves the four desired outcomes and both refusals in the
[original holdout](../cases.json). Core confirmed that a caller can keep resource
states on separate control-flow edges. It cannot invent a later acknowledgement
or return a general sum of arbitrary live frames behind one flat success exit.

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

Both routes now execute. The independent hand-Core driver qualified at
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

Run either route with matching committed sources and built Core tools:

```sh
.venv/bin/python surface/tests/operations/whole_read/staged/check.py \
  --lake PATH --core-tools-built-from REV --artifacts FRESH_DIRECTORY
# Add --surface-units for actual Surface forwarding units.
```

This remains a Core driver linked to Surface units, not one composed Surface
program. Count the caller, adapters, handlers and complete context in later
source comparisons. No broader source grammar, first-class resource sum,
implicit cleanup or physical I/O guarantee is introduced.
