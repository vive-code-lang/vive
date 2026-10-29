# Explicit stages for a complete read lifecycle

This follow-up preserves the four desired outcomes and both refusals in the
[original holdout](../cases.json). Core confirmed that a caller can keep resource
states on separate control-flow edges. It cannot invent a later acknowledgement
or return a general sum of arbitrary live frames behind one flat success exit.

The planned driver calls `target_first`, `late_ack` and `recycle` separately.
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

First qualify an independent hand-Core driver. Then substitute separately
generated private Surface forwarding units through actual normal tools while
keeping the observations unchanged. Count the caller, adapters and complete
context in later source comparisons. That second route will still be a Core
driver linked to Surface units, not a single composed Surface program.

Implementation and execution are pending at this corpus checkpoint. No broader
source grammar, first-class resource sum, implicit cleanup or physical I/O
guarantee is introduced.
