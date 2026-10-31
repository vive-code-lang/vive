# Paired dispatch investigation

The actual public baseline and deferred-import replay are retained separately.
They both favor grouping over individual exports, but they do not establish a
full-workflow benefit from the import refactor: absolute times and relative
improvements vary across the two runs. Preserve that mixed result.

Freeze a controlled investigation before measurement. Compare production
dispatch source `90874081` with `e30e2448`, using two ignored source snapshots.
Assert that **only `surface/compiler/cli.py` differs** across those revisions in
the launcher/compiler/tools scope. Reconstruct that exact tracked scope for each
revision, retaining Git pins and comparing all copied bytes; no main checkout,
branch, history or Core file is changed. Invoke each snapshot's actual launcher
against the same original source fixtures and real prebuilt Core tools.

Alternate before/after inside nine rounds for each plain/module and inline/shared
form: 72 groups, 36 pairs, 936 child commands. Pin both treatments to the same
available CPU and record it; this still does not isolate frequency or other host
load. Include group emission, each Core admission/C export, Clang object and
shared-library link. Retain source-checked metadata, exact qualified Core/C/maps,
artifact sizes, per-command CPU/RSS, all raw pairs and receiver wall time. Compare
emission and complete command sums separately, with paired ratios and direction
counts. Do not select only a favorable form or sample.

This isolates dispatch code with equivalent group publication semantics. It is
a controlled snapshot investigation, not another claim about the normal live
checkout, cold builds, runtime speed, whole-agent tokens or database deployment.
The earlier actual-launcher runs remain the user-workflow measurements. If the
paired effect is small or unresolved, say so; removing a duplicate import does
not itself prove a faster full compiler workflow. No further optimization is
admitted by the experiment.
