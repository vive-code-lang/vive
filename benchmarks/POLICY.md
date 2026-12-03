# Microbenchmark policy

A useful case distinguishes two plausible causes of a cost or two implementations you might ship. The [runner guide](README.md) shows how to measure one case. Use this policy when choosing inputs, deciding what to run next and writing up the result.

## Start with the decision

Write the question in the case guide and name the smallest effect that would change your decision. Suppose a comparator change speeds up scans of common prefixes. Compare the change on public document IDs that differ near the start and IDs that differ at the last byte. A larger saving on the late mismatch supports the scan hypothesis. Similar savings on both suggest a change in the fixed cost of the call. The [DocID comparison guide](cases/stdlib/primitives/key_compare/README.md) explains which inputs came from the database and how the late mismatches were constructed.

Find the closest case with `./benchmarks/bench list '*'`. Inspect its `case.toml` and `workload.cpp`. Extend it if another input shape answers your question through the same API. Use a [study](studies/README.md) when you need a different observer, such as an allocation counter, a fresh compiler process or a live service. Search [earlier experiments](README.md#historical-performance-evidence) for a reusable input or independent control.

## Reduce the workload around the real operation

Start from the application's call site. Keep its API, input distribution, state transitions and any threshold that affects the decision. The [PNG case](cases/ports/ffmpeg/video/png/README.md) reconstructs captured rows through the row API. The [Matroska FIFO](cases/ports/ffmpeg/formats/mkv_shared/README.md) preserves packet ownership transfers and node release. For a capacity decision, keep the key count fixed and compare growth on insertion with upfront reservation.

Check a reduced fixture against the original capture, trace or enclosing run. If the change targets memory behavior, preserve the working set. For a compiler pass, take a second measurement around the compiler invocation to see how much of its cost the pass accounts for. In the [range-planning comparison](studies/core/range_planning/README.md), the indexed pass roughly halved the isolated time, while the full export timings were nearly level. Keep both clocks in the report.

## Keep the iteration loop short

Define the unit and the beginning and end of the clock. For a warm operation, prepare inputs and run the oracle before starting the timer. Include allocation or setup when it belongs to the operation the caller pays for. The [DefraDB query study](studies/defradb/query_node_linker/README.md) measures fresh and initialized plan nodes separately.

Measure the affected case first. Widen the selection if the change reaches shared code. Use a saved build for repeats with the same products and fresh seeds. If adding a case to the default suite, measure the change in suite wall time with prepared products. You can keep an expensive diagnostic selectable by name. The [curated comparison](results/2026-11-02-curated/README.md) reports suite wall time on each host separately from build time and application checks.

## Compare equivalent work

Give each implementation the same corpus, API semantics and unit of work. For compiler changes, export the same program through each revision and use its matching runtime. Keep optimization levels and target settings comparable for independent C++ and Rust implementations. Check each complete observable result, including partial writes and refusals, against an independent oracle. The runner also compares checksums on the timed blocks. Rerun every arm if the input, unit or timed boundary changes.

Use [paired comparisons](README.md#compare-alternatives) with the chosen effect size. Check that the intervals exclude parity in the same direction across seeds. If the interval straddles parity, use longer samples or more blocks to resolve the effect. Report by host and toolchain. The [two-host PCM comparison](results/2026-11-02-curated/README.md) found a roughly 38-fold increase in time on Xeon, while the M5 result was unresolved.

[Replay the inputs and inspect generated code](README.md#check-and-diagnose) to investigate a gap. When timing shifts repeat but the hot instructions look alike, relink the same objects at several text offsets and record the addresses of the timed entry and its hot callee. If the ranking reverses, report the variation across placements before attributing the effect to a source change. [Text placement](results/2026-11-06-core-followups/text-placement.md) · [Ordered-run scan](results/2026-11-06-collection-apis/scoped-direction.md)

## Revise the selection as the code matures

Shrink a fixture when the smaller input preserves the signal. Replace a prototype with the implemented path when it answers the same question. Merge shapes that lead to the same decision, keeping an inexpensive regression case if it guards a known failure. Retire the default selector when the distinction ceases to matter.

Keep the reader instructions with the change that affects them. Use the [repository documentation standard](../docs/documentation.md) and update the owning file.

| Change | Where to document and check it |
| --- | --- |
| Input, API or case shape | Update the [case definition and harness](cases/). In the case guide, identify the caller, input origin, operations per call, timed region, oracle and expected success or refusal. Link the definition for exact names and units. Run the guide's `check` command from the repository root. |
| Default selection or standalone study | Update [suite.toml](suite.toml). Verify that the selector appears in `./benchmarks/bench list` or `./benchmarks/bench study`. For a study, link the guide from the [study index](studies/README.md), state its working directory, prerequisites and output paths, and run its documented check. |
| New performance finding | Add a dated [result](results/) with the source and tool revisions, host, commands, inputs, seeds, timing boundaries, units, uncertainty and actual exit status. Explain what the result supports and link the original per-sample reports. Record failures alongside successes. |
| Retired command or corrected finding | Point the maintained guide to the replacement or to a revision with the original recipe. Link a correction to the earlier report and preserve its original observations. |

Use the runner's ignored cache or task scratch for iterations. For published comparisons, review the payload for public release, then archive raw observations and the diagnostics needed for the conclusion. Link the release and its restore group from the result. [Evidence publishing and restoration](../docs/artifacts/README.md)
