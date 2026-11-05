# Public export costs

**Grouping improves these successful compile workflows. Removing duplicate
imports has a small, unresolved effect on the complete workflow.** The studies
keep those conclusions separate. No result below establishes whole-agent token
efficiency, runtime speed or application binary superiority.

## Actual normal command

The frozen [public protocol](COST_PLAN.md), receiver `561c97e1`, first runs on
source `90874081` with Core tools `7d2c2708`. All 40 treatment groups / 560
commands are retained: two source families, inline/shared and five alternating
rounds. Every successful pair has identical Core/maps/C and object/shared sizes.

| Workflow | Separate exports | One public group | Less summed command time |
| --- | ---: | ---: | ---: |
| Four plain entries / inline | 722 ms | 496 ms | 31.3% |
| Four plain entries / shared | 691 ms | 454 ms | 34.3% |
| Two module entries / inline | 319 ms | 241 ms | 24.2% |
| Two module entries / shared | 326 ms | 286 ms | 12.2% |

These are medians of summed complete child commands, including source emission,
Core admission, C export, Clang compilation and shared linking. Receiver wall
time is separate because it includes receipt/file bookkeeping. Core tools are
prebuilt; cold installs, dependency refresh and runtime execution are excluded.

The grouped tool additionally produces APIs, an opaque source-scope revision
and a completion manifest. Those real costs are included. The old independent
single-export workflow has a weaker **group failure** contract, so this compares
the same successful compile products, not an equal-failure-contract agent trial.
For inline plain entries, emitted Core/map/manifest bytes increase from 5,205
to 8,282; module entries increase from 5,100 to 6,770.

Source-emission argv/returned-stdout templates cost 316→163 tokens for the plain
inline group under cl100k, but 152→142 for modules; o200k counts are 321→166 and
160→147. These exclude teaching, tool envelopes, backend context, model turns,
repairs and failed tasks. The ordinary emitter is silent with `--output`; the
new success response is charged. Neither template ratio is a whole-agent result.

## Import cleanup: retain the mixed observations

An import trace finds both `compiler.frontend` and `surface.compiler.frontend`
on the normal grouped route. Refactor `e30e2448` loads the ordinary scalar
pipeline after tool dispatch. Actual normal behavior/refusal replay remains
unchanged and all 902 units pass at that step.

The second actual-launcher run retains another 40 groups / 560 commands. Grouped
workflows remain faster than the corresponding separate exports by 12.0–30.8%,
but their absolute medians rise to 516/495/292/312 ms. Plain group emission falls
from about 87 to 77 ms while module emission rises from 80 to 86 ms. Separate
workflow timings drift too. These sequential runs **do not establish a reliable
full-workflow improvement from the refactor**; no sample is discarded.

## Controlled paired snapshots

The [paired protocol](DISPATCH_PLAN.md), receiver `07d72b8a`, reconstructs exact
tracked launcher/compiler/tools snapshots from `90874081` and `e30e2448`. Only
`cli.py` differs. Both use the same original source, live prebuilt backends and
one pinned available CPU. All 72 groups / 936 commands and 36 pairs remain;
every Core/C/map and paired artifact size matches qualification.

| Form | Median paired after/before | After faster, out of 9 | Median emission ratio |
| --- | ---: | ---: | ---: |
| Plain / inline | 0.983 | 7 | 0.966 |
| Plain / shared | 0.994 | 5 | 0.945 |
| Modules / inline | 0.994 | 5 | 0.956 |
| Modules / shared | 0.986 | 5 | 0.990 |

The complete-command median paired reductions are only 0.6–1.7%, with mixed
directions; emission ratios improve about 1–5.5%. Before/after independent
medians differ from medians of paired ratios and also retain losses. CPU pinning
does not isolate frequency or external load. This is a controlled source-snapshot
investigation, not a replacement live-checkout measurement. Keep the cleanup,
but do not headline a compiler speedup from removing an import.

The later [matched backend study](BACKEND_COSTS.md) retains the actual named
bundle/export-many comparison, with small mixed full-workflow gains and unchanged
library sizes. Continue examining backend/export/link costs. Compare a strong existing named-export control with any new bundle
path; charge aggregation source, metadata and all linker/runtime bytes. Preserve
the ordinary per-entry ABI and publication tests. No new backend is selected.

[Public baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/public-costs.json) ·
[Actual deferred replay](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/public-costs-deferred.json) ·
[Paired snapshots](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/dispatch-paired.json)
