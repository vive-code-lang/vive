# Ordered byte comparisons and eight-byte transposes

On the M5 Max, the new byte comparator took **29–36% less time** on the 63-byte late mismatch. On the Xeon 8573C, the new transpose took **30–31% less time** on the 320 × 48 eight-byte copy. Both comparisons use the previous release as the control and include the public Core entry checks. [Key timings](keys.tsv) · [Transpose timings and competing scalar widths](transpose.tsv) · [Revisions, flags and CPUs](conditions.json)

## Why the old estimates missed

**A short suffix can be expensive.** After the first word and three pairs of equal words, the previous M5 lowering still had to compare seven individual bytes of a 63-byte span. A mismatch inside a pair could also send execution back through words already inspected for equality. The replacement compares complete words in address order and finishes with one word ending at the boundary. Any bytes shared with the preceding read have already compared equal. This works at any alignment. Short inputs keep a byte loop and long matching prefixes can transfer to libc. Compared with the earlier release `24f0a2b27`, the new 63-byte case took 0.865× and 0.851× as long. [Byte-order lowering](../../../core/runtime/vive_core.h) · [Paired development treatments](span-calibration.json.gz)

**Equal tile dimensions can produce different machine code.** For 320 × 48, both width 2 and width 4 divide both axes exactly. Clang 18 vectorized the width-2 point loop with gathers and expanded the width-4 loop into scalar moves. The previous model gave each width a price by edge class. It could neither predict that instruction selection nor account for the cache placement of the two views. A forced scalar winner also changed across placements. The comparison now draws new address offsets for every block and gives all treatments the same addresses within it. [Calibration and comparison tooling](../../studies/core/range_planning/README.md)

The Xeon lowering explicitly transfers a 2 × 2 group using two adjacent input loads, rearranges the four words in registers and writes two adjacent output pairs. The planner counts complete groups, and scalar copies cover the final row or column. Among power-of-two thresholds, admitting at 32 complete groups minimized the worst measured loss across 30 development rectangles. Without a threshold, one tiny rectangle took 1.55× as long. [Crossover analysis](crossover.tsv) · [Planner and eligibility rules](../../../core/Vive/Core/Optimize/Loops/Affine/Transpose.lean)

The column panel also limits how many input streams compete for the same L1 sets. On this Xeon, a 1,536-byte pitch visits eight of the 64 sets. Reserving six ways per set allows 48 columns of the 192 × 160 copy to share a panel. The unblocked pair loop took 1.13× the previous time in the calibration. The panel took 0.70×. The compiler uses the byte pitch to make this decision. The existing dependence and extent checks protect the fast path. A visible scalar result, an addressable scalar write, or another point effect keeps the ordinary point loop. The qualified path covers fixed extents and disjoint views of the same eight-byte layout, including unaligned and padded views. [Panel treatments](panel-calibration.json.gz) · [Native lowering](../../../core/Vive/Core/Native/LoopAffine.lean)

## Fresh workloads

Each seed ran 17 randomized, paired timing blocks. Geometric means give each case equal weight. The diagnostic sizes and the development treatments were kept separate from the fresh comparisons. [Raw layout samples](layout-samples.json.gz)

| Native elapsed time, new / previous | Seed 431 | Seed 1667 |
| --- | ---: | ---: |
| M5 Max, original 63-byte late mismatch | 0.706 | 0.639 |
| M5 Max, 135 fresh key cases | 0.925 | 0.916 |
| Xeon, original 320 × 48 word transpose | 0.693 | 0.703 |
| Xeon, 29 fresh word rectangles | 0.682 | 0.683 |

The key comparison varied lengths from 2 to 3,073 bytes, independent alignment, mismatch position and equality. One corpus mixed lengths and included proper prefixes. All five mismatch-position groups improved on average except early mismatches, which took 1.031× / 1.000×. Equal eight-byte keys took at least 10% longer in both seeds. Late mismatches averaged 0.889× / 0.872×. [Each key case](keys.tsv) · [Reproduction commands](../../studies/stdlib/byte_order/README.md)

The rectangles included single rows, narrow columns, odd edges, large strides and pairs of pitches that revisit different cache sets. The 320 × 48 lowering beat every measured scalar width in both runs. Across the fresh rectangles the selected time averaged 1.016× / 1.014× the fastest measured treatment, including the new lowering. Two short, wide cases favored the old release. The 32 × 245 case took 11–13% longer and the 39 × 216 case took 2–4% longer. On the latter the chosen time was 1.20–1.23× the fastest alternative. The table identifies shapes where no forced scalar tile was admitted. [Every shape, selected panel and runner-up](transpose.tsv)

## Full suite and compilation cost

All 44 benchmark cases matched their checksums on M5 Max and Xeon, across both native seeds. No case exceeded a 5% regression in both seeds with both per-seed 95% sign-test intervals above one. On the M5 Max public DocID corpus the early mismatch took 1.043× / 1.039× and the late mismatch took 0.911× / 0.900×. The Xeon key comparator and four-byte FFmpeg transpose produced byte-identical executable sections to the previous release. [Full suite, including Clang C++ and Rust](suite.tsv) · [Randomized timing blocks](suite-samples.json.gz)

On the 17 M5 Max compiler inputs the isolated optimizer took a median 0.995× / 0.997×, while complete command-line C export took 1.034× / 1.036×. On the 320 × 48 procedure specifically, the median in-process export of an already loaded program increased by **2.6 µs**. These clocks measure compiler work separately from the native runtime in the table above. [Compiler suite](compiler.tsv) · [Affected procedures](affected-compiler.tsv) · [Compiler observations](compiler-samples.json.gz)

All 32 normal candidate transpose exports reproduced from the Xeon build. The loop and host integration suites and Lean declaration audit passed on both hosts. The scanner qualification uses protected pages at both ends of a view and tests every first mismatch through 161 bytes. The transpose qualification compares unaligned big-endian data, padded destinations, short-buffer refusal prefixes and the last loaded word when the caller observes it.
