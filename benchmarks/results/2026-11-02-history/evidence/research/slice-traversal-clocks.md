# Position-only chunks and resident iterators

Three historical schedules cover 96 position-only chunk/window geometries, 64 resident-iterator geometries and 24 old/new owning-comparator geometries. Their original source receipts contain 5,078 fresh child processes, including calibration. Regrading all saved digests, process affinity, arm orders, CPU/wall measurements and sibling ticks reproduces 1,472 admitted groups, all 304 elapsed table rows and all 12 owning-comparator decisions. The 2,472-child position-only tape was retained verbatim in the later source handoff and is counted once. [Original sources, selectors and command line](../../../../studies/stdlib/slice_traversal_clocks/)

On the Xeon Platinum 8573C, all three public studies issued the checked programs, linked both object orders, ran their resident queries and checked the results. The first runs used the historical compiler and language controls. Two further seeds used Core `b5df8260`, Core `c6014b6e`, Rust 1.88 and Clang++ 18.1.3 on every original geometry. The 24 ms source, shipping and causal-control cohorts admitted 1,168 of 1,256 attempted groups with zero busy ticks on sibling CPU89 and at least 0.98 child CPU/wall on CPU88. The 8,648 children in those cohorts are separate from the 80 children in the six warm ordinary commands. The original 175 ms schedule is selectable and its historical measurements are retained. [Fresh process records, per-query ratios, original grades and guest counters](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/slice-traversal-clocks.json.gz)

| Study selection | Warm historical command | Warm four-arm command | Original children | Fresh checked/reference/allocation calls across historical and shipping controls |
| --- | ---: | ---: | ---: | ---: |
| Position-only ranges | 0.294 s | 0.340 s | 2,472 | 3,456 / 288 / 288 |
| Resident iterators | 0.270 s | 0.344 s | 1,350 | 2,304 / 192 / 192 |
| Owner-order comparison | 0.332 s | 0.337 s | 1,256 | 576 / 0 / 60 |

The two shipping compilers produced byte-identical worker objects in all six study/payload combinations, and byte-identical executables in both link orders. No shipping cell showed a greater than 10% post-unification slowdown on both seeds. The historical revised owning comparator was faster than its previous version in four of the twelve two-placement decisions and slower in none. The general checked cursor costs are tracked in [#144](https://github.com/vive-code-lang/vive/issues/144).

## Width-one windows and chunks

The position query mixes each range length and a Boolean endpoint equality into an unsigned 64-bit digest. Both endpoints of a one-element range are the same resident. Every element therefore contributes the fixed recurrence `digest = digest * 1089 + 34`. The independently authored Clang++ and Rust clients eliminate all payload reads for this case. The ordinary checked query still advances its iterator and calls the endpoint comparison.

The following elapsed ranges combine two seeds and both link orders on 65,536 prepared residents. The instruction counts cover three complete clock-first queries. “Equality” changes only the singleton comparison. “Counted fold” expresses the entire equivalent width-one digest in checked source.

| Payload and query | Checked / Rust elapsed | Checked / Clang++ elapsed | Counted fold / Rust elapsed | Guest instructions, checked → equality → counted fold | Rust / Clang++ instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Word window | 9.84–10.09× | 9.81–10.19× | 0.987–1.007× | 5,701,779 → 5,308,563 → 98,433 | 98,406 / 98,430 |
| Owner window | 17.04–17.74× | 17.48–17.84× | 0.947–1.016× | 10,223,775 → 5,898,402 → 98,436 | 98,421 / 98,445 |
| Word chunk | 17.64–17.99× | 17.44–17.84× | 0.983–1.014× | 9,830,571 → 8,847,531 → 98,427 | 98,406 / 98,430 |
| Owner chunk | 24.14–24.43× | 24.06–24.32× | 0.994–1.030× | 16,318,647 → 9,633,972 → 98,430 | 98,421 / 98,445 |

The owner chunk issued 2,752,539 guest data reads. Folding equality reduced them to 393,243, and the counted fold used 30, equal to Rust. The six checked/language/control programs passed 3,456 linked query checks, 384 reference observations and 288 allocation histories. The source interventions identify the remaining traversal work. They preserve every original query mode, including modes whose endpoints can be distinct. The later pivot-based resident-value study has a different result function at width one. [Equality control](../../../../studies/stdlib/slice_traversal_clocks/singleton_equality.patch) · [Counted fold](../../../../studies/stdlib/slice_traversal_clocks/singleton_fold.patch) · [Resident-value study](../../../../studies/stdlib/slice_resident_values/) [Singleton range specialization #276](https://github.com/vive-code-lang/vive/issues/276)
