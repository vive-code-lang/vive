# Microbenchmark policy

## Start with the decision

State what you would change and what result would distinguish the alternatives. If a comparator change reduces the cost of scanning a common prefix, it should save more time on late DocID mismatches than on early ones. Similar savings on both suggest a lower fixed cost per comparison. Choose the smallest effect that would change the decision. [DocID comparison cases](cases/stdlib/primitives/key_compare/README.md)

Start with `./benchmarks/bench list --area AREA` and inspect the nearest workload's `case.toml` inputs. The same launcher offers `study --area AREA` for scoped studies and `coverage QUERY --details` for earlier experiments. Extend or refactor an existing fixture or driver if it can answer the new question. Add a separate case when it exposes a distinct mechanism or can lead to a different decision. [Maintained selection](suite.toml) · [Historical index](README.md#historical-performance-evidence)

## Reduce the workload around the real operation

Keep the hot operation on its normal API or ABI. Reduce input count, repetitions or surrounding application work while preserving the data distribution, state and thresholds that drive the cost. The PNG case cycles through the packed profile's 76 Paeth rows via the row API. The Matroska FIFO uses captured packets and preserves ownership moves and node release. The DocID comparison uses recorded public IDs and changes the last digit to isolate a late mismatch. [PNG rows](cases/ports/ffmpeg/video/png/README.md) · [Matroska packets](cases/ports/ffmpeg/formats/mkv_shared/README.md) · [DocID inputs](cases/stdlib/primitives/key_compare/README.md)

Keep shapes on both sides of a threshold when crossing it changes the mechanism. For a reservation decision, the owning-set cases hold the key count fixed and vary whether the set grows on insertion. Use a captured input, trace or enclosing run to check that the reduction still reaches the relevant path. Preserve the working-set size when memory behavior drives the decision. Use a scoped study when the compiler, allocation or application boundary matters. The range-planning study measures the checked pass and a real compiler export separately. In its archived comparison, the indexed pass took about half as long as its predecessor, while complete compiler timings were nearly level. [Maintained shapes](suite.toml) · [Range-planning clocks](studies/core/range_planning/README.md)

## Keep the iteration loop short

Name what the clock includes and report its unit. For a warm measurement, keep builds, fixture setup, warm-up and correctness checks outside the timer. Include setup or allocation when it belongs to the operation under study. The DefraDB query study times fresh and initialized plan nodes separately. [Query-node clocks](studies/defradb/query_node_linker/README.md)

Start with `run CASE` on the baseline and candidate under consideration. Rebuild the affected case after changing its compiler, workload, fixture or flags. Use `run CASE --built DIR` for repeated measurements of the same products on the same host. Widen to the affected areas when a change reaches shared code. Measure prepared suite time when extending the default selection. Leave a larger diagnostic input selectable by name when the smaller input answers the everyday question. The November 2026 comparison ran 32 native cases in 2.62–3.11 seconds with prepared products. The scoped studies and HTTP replication check ran separately. The replication time covers the whole functional check. [Runner guide](README.md) · [Measured runs and studies](results/2026-11-02-curated/README.md)

## Compare equivalent work

Give the relevant arms the same inputs, API semantics and unit of work. When a fixture, timed boundary or unit changes, rerun both alternatives under the revised definition. For compiler changes, compile the same benchmark source with both Vive revisions and link each with its matching runtime. Use independent Clang++ and Rust implementations where applicable, with comparable optimization and target settings. Check the complete observable result of each arm against an independent oracle outside the clock. The native runner also checks the witnesses from its timed blocks. [Runner guide](README.md)

Use `compare --minimum-effect` to look for a paired median shift large enough to change the decision. Check that its interval excludes parity in the same direction across independent seeds. Use longer samples or more blocks when variation obscures the effect. Report results by host and toolchain. The curated comparison used two seeds per host and `--minimum-effect 0.05`. PCM copy took about 38× its pre-unification time on Xeon, while the M5 result was unresolved. The Xeon gap still makes PCM copy worth keeping. [Curated comparison](results/2026-11-02-curated/README.md)

For a focused diagnosis, `replay` takes the saved case, arm, call count and sample seed. Use `diagnose` to inspect generated C, disassembly and build commands when tracing a gap to lowering or native code generation. [Diagnostic commands](README.md#check-and-diagnose)

When two builds give a repeatable timing difference that the hot instructions do not explain, keep the stock clocks and relink the same worker objects at several text offsets. Record the addresses of the timed entry and its hot callee. If the ranking reverses, report the range across placements before attributing a speedup or regression to a source change. [Text comparisons](results/2026-11-06-core-followups/text-placement.md) · [Ordered-run scan](results/2026-11-06-collection-apis/scoped-direction.md)

## Revise the selection as the code matures

Shrink a case when a smaller fixture preserves its signal. Replace a prototype fixture when the implemented path can answer the same question. Merge overlapping cases that exercise the same mechanism and support the same decision. A cheap case can still guard against a known regression after timings converge. Retire a case from the maintained selection when the path or distinction ceases to matter.

Keep the case definition, independent controls and compact comparison in Git. Include the source revisions, input recipe, timed boundary and command. For a published comparison, archive the per-sample observations and any diagnostics the conclusion depends on in a private Vive release. Link the release and restore group from the result summary. Routine iterations can stay in the runner’s ignored cache. [Evidence storage](../docs/artifacts/README.md) · [Historical evidence and replay](README.md#historical-performance-evidence)
