# Bundle backend costs

**Batching reduces the C-export stage; complete-workflow gains are small and
mixed. Library sizes are unchanged.** The [frozen protocol](BACKEND_COST_PLAN.md)
keeps the same public Source command, completion contract, Core admission,
selected symbols and one-library goal on both sides.

Receiver `4542bd95` runs on published `d5fa0e3f`, with Core tools built from
`ebe20c9f` and independently qualified normal artifacts from `14391616`. Every
Core/map/API/import and generated C matches qualification. All 72 groups / 360
commands and nine alternating pairs per form are retained, on one pinned CPU.

| Form | Separate C exports | One bulk C export | Median paired full ratio | Bulk faster, of 9 |
| --- | ---: | ---: | ---: | ---: |
| Plain / inline | 345 ms | 331 ms | 0.987 | 6 |
| Plain / shared | 329 ms | 329 ms | 0.979 | 6 |
| Modules / inline | 242 ms | 236 ms | 0.929 | 6 |
| Modules / shared | 246 ms | 229 ms | 0.965 | 5 |

Time columns are independent medians of summed child compiler-command times.
The ratio is the median of paired bulk/separate sums; these different summaries
need not give the same percentage. All individual paired ratios remain in the
[raw report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/backend-costs.json).
No slower sample is discarded. Receiver wall time includes additional validation
and receipt/file bookkeeping and is retained separately.

Median paired C-export ratios are 0.375/0.356/0.563/0.577: approximately 42–64%
less time in that stage. Full-workflow median paired reductions are only
1.3/2.1/7.1/3.5%, with mixed directions. Real Source emission and Git/manifest
work take roughly 88–99 ms; compiling/linking the C units takes roughly
124–222 ms. Those stages dominate these small examples. This motivates further
compiler-cost experiments, not a broad speed claim for the bundle option.

Both arms already compile all C units into **one** library with one identical
Clang invocation. Ordinary packaging overhead is not used to inflate the control.
The complete shared library is 14,896 bytes for the plain group and 14,744 for
the module group, identical across paired arms and qualification. Emitted
Core/map/manifest/aggregation bytes are 8,416/8,432/6,858/7,632 for the four forms;
generated C bytes are 4,751/4,751/3,106/3,830. Every output inventory is retained.
These are the library files, not an installed application or operating-system
runtime dependency closure. No binary-size improvement is established here.

Both treatments use the same Source publication rules. The study covers
successful compilation; neither workflow promises an atomic native build after
backend failure. Cold installs, multicore throughput, runtime performance,
whole-agent token/repair costs and complete deployment parity remain unmeasured.
Do not promote finite behavior checks into a native-refinement theorem.
