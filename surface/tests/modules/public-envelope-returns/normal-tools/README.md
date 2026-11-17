# Editor changes with checked custody

The ordinary transaction passes39expected statuses at `be4925d9a`: two stale
refusals leave files unchanged, a fresh edit changes only client A, and restoration
recovers the original bytes, APIs and content-based revisions.

[Actual snapshot replay](check.py) at `0d0baf562` / tools `9d5c39fa4` passes258
statuses,32 Reference/64 native observations and16compile cells. It checks all20
actual saved files before execution, complete candidate actor outputs, raw sentinel
and guarded-host output. All32 executable ELFs were retired (983040 allocated bytes).

[Verified evidence](../../../../../docs/research/results/public-envelope-editor-linux-20261117.json)
retains original receipts and exact inputs. The [frozen phase table](PHASE-PUBLICATIONS.json)
reuses16values with [explicit provenance](PROVENANCE.json). Two actor stimuli are
repeated; no old unflushed control, entry timing proof, new history, fresh full,
performance or whole-agent claim is made. The authored constant conversion changes
runtime input policy even though the public API remains equal.
