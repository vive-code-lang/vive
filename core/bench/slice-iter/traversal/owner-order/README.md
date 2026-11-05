# Borrowed owning-element ordering

A borrowed owner compares its words in order. At the first unequal pair, only the less and greater outcomes remain possible. The shared key template now selects one of those two codes directly. Equal common prefixes still compare lengths. This applies to any checked caller of the borrowed-owner comparator. The unchanged word specialization rebuilt to exactly the two original timed executable images. [Template](../../../../std/structural_keys.vive) · [Full-word equivalence](Order.lean)

The table shows median microseconds to scan 65,536 resident two-word owners. Each entry gives the clock-first and kernel-first link layouts, in that order. Each arm builds its arrays before the timed call. The C++20 control stores an owned heap pointer and a length in each element and scans a span of those descriptors. The scanned owner is compared with a distinct resident pivot except when the scan reaches the pivot itself. [C++ control](stock.cpp) · [Vive traversal](../workload.vive)

| Traversal | Previous Vive | Updated Vive | Rust 1.88 | C++20 |
| --- | ---: | ---: | ---: | ---: |
| Forward | 148.8 / 150.2 | 130.8 / 130.2 | 132.9 / 133.1 | 144.4 / 145.4 |
| Reverse | 147.5 / 148.0 | 147.0 / 124.2 | 140.8 / 141.0 | 145.3 / 145.7 |
| Alternating | 162.6 / 162.5 | 143.7 / 134.0 | 144.6 / 141.7 | 174.8 / 174.1 |

Forward owning time fell by 12.2% and 13.4% in the two layouts. Alternating traversal improved in both layouts. Reverse showed a clear gain only when the kernel was linked first. Across both data sizes, four of twelve two-layout comparisons met the 5% gain criterion, and none met the loss criterion. The original word-forward results remained about 77 µs in Vive and 88 µs in Rust, with C++ at about 72 µs. [Paired ratios](results/fast-ratios.tsv) · [Control ratios](results/controls-ratios.tsv)

Callgrind counted 34 instructions per forward owning element in the original Vive program and 32 after the change. There were six conditional branches per element in both. The original Rust program used 35 instructions and four conditional branches. Both original programs had about 0.75 simulated L1 data-read misses per element. These are instruction and simulation observations from the original and candidate images, separate from the elapsed measurements. [Original profiles](results/original-instructions.tsv) · [Candidate profiles](results/candidate-instructions.tsv)

The elapsed study admitted 192 of 266 four-arm groups across 24 cells. Each admitted sample had at least 99.29% CPU/wall and zero busy ticks on the sibling. The original runs used `93f2f51a` for Vive and Rust and `0d5643cf` for the candidate. The public-parent build reproduced every one of the sixteen timed images. [Source lineage](results/source-lineage.json) · [Groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/slice-iter/traversal/owner-order/results/strategies-groups.jsonl.gz) · [Samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/slice-iter/traversal/owner-order/results/strategies-samples.jsonl.gz)

Run `python3 bench/slice-iter/traversal/owner-order/check.py --sanitize` from `core/` for 801 comparisons covering unsigned boundaries, equality and prefix exhaustion. To repeat the elapsed study, prepare the original and candidate outputs using their respective `bench/slice-iter/traversal/measure.py --out DIR` commands. Then run `python3 bench/slice-iter/traversal/owner-order/compare.py --baseline OLD --candidate NEW --baseline-root ORIGINAL_CHECKOUT --out OUT --cpu ID` at the candidate source. Omitting `--cpu` runs only the four-arm semantic and C++ allocation controls. [Comparison runner](compare.py)
