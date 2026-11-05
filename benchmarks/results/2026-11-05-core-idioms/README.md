# Adopting typed places, stored variants, static permissions and byte windows

On the Apple M5 Max, the two-document DefraDB witness used **five allocations per call**, down from **nine**. It constructs the documents, clones text, clears the original field, overwrites the input and scratch, and reads an octet of the owned copy. A variant stores each active payload directly. The Opus parser validates a byte window and reads header fields at constant offsets.

## Native runtime

Each pair runs in one process. The port driver alternates the before/after order and checks every result and refused-output sentinel. The five existing workloads use their original clock. Each binary was linked in two orders. The time columns are medians from the forward link. The change columns are medians of per-round ratios for each link, so they can differ from the ratio of the two time columns. Negative change means less time. [Port caller](ports.c) · [Five-workload caller](../2026-11-04-places-variants/clock.c)

| Workload | Before, ns/call | After, ns/call | Paired change | Reverse link |
|---|---:|---:|---:|---:|
| DefraDB two-document text copy and read | 169.56 | 99.25 | -42.4% | -42.1% |
| Opus header, accepted | 2.45 | 2.48 | +2.0% | +2.9% |
| Opus header, one byte short | 1.78 | 1.67 | -5.8% | +2.6% |
| Opus header, one short in seven | 3.00 | 3.05 | +1.6% | +2.0% |
| B-tree replacement | 822.44 | 826.50 | +0.8% | +0.8% |
| Policy hash table | 1,555.00 | 1,571.75 | +0.6% | -0.8% |
| Map entry | 39.66 | 39.19 | -0.9% | +0.0% |
| BMP header | 5.12 | 5.02 | -2.3% | +1.5% |
| Record-row swap and field read | 3.55 | 3.61 | +6.2% | +0.6% |

The DefraDB copy ran faster in both link orders. Accepted Opus headers took slightly longer in both. The short-input result changed direction between links. The five earlier workloads retained their allocation counts. On unchanged source, the B-tree, hash and map object instruction bytes matched the baseline exactly. The migrated B-tree has a smaller instruction section. [Port clocks](ports-runtime-forward.csv) · [Reverse port clocks](ports-runtime-reverse.csv) · [Port allocations](ports-allocations-forward.csv) · [Five workloads](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-05-core-idioms/native.csv) · [Reverse link](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-05-core-idioms/native-reversed.csv) · [Allocations](allocations.csv) · [Instruction sizes](code-size.csv)

## Compiler time

Each column shows median milliseconds before and after, with warm files and a fresh process per invocation. Core export includes loading, checking, optimization and C emission. Clang compilation is measured separately. The 18 interleaved rounds also include the new compiler on the original source. [All three arms](compiler.json)

| Source | Core check, ms | Core to C, ms | Clang to object, ms |
|---|---:|---:|---:|
| B-tree replacement | 38.49 → 38.03 | 47.42 → 48.32 | 138.87 → 139.27 |
| Policy hash table | 19.91 → 19.06 | 24.37 → 24.66 | 93.05 → 93.57 |
| Map entry | 20.27 → 20.17 | 22.94 → 22.90 | 74.49 → 72.97 |
| BMP header | 12.98 → 12.22 | 13.61 → 12.99 | 59.59 → 59.18 |
| Record-row swap and field read | 13.76 → 12.78 | 15.57 → 15.49 | 55.90 → 56.35 |

With forty independently guarded views, complete export took **16.70 → 13.84 ms**. With forty measurements of a single view, it took **14.65 → 14.61 ms**. Both compilers produced the expected native sum and preserved an output sentinel on a short view. [Export samples](wide-export.csv) · [Generated regression inputs](../../../core/tests/integration/checked_optimizer/Decisions.lean)

## Bounds decisions

The old fixed-byte analysis and the general difference solver ran on the same admitted procedures. The five corpora contributed 463 prior positive decisions. The general solver recovered all 463. Procedures are deduplicated by origin and name within each corpus. Three FFmpeg inputs were refused by admission, comprising the historical Paeth first attempt and two archived hflip candidates. They contribute no decisions. [Corpus counts](bounds.csv) · [Replay](Bounds.lean)

A single over-budget projection initially missed all forty guarded reads in the many-view control. The planner now splits independent endpoint pairs and retains available facts for a single large pair. The final solver recovered all eighty guarded reads across the two additional controls. Their unguarded tail accesses retain the bounds check.

## Reproduction

Baseline compiler and source are from `b8998d33d`. The measured code is identical at the subsequent Surface checkpoint `376cc4d51`. The new compiler is `a932be806`. Native clocks used Apple Clang 21.0.0 at `-O3` on macOS 26.7.2. Prepare the two checkouts and build `vive` and `nativeC` in each Core directory.

```sh
python3 benchmarks/results/2026-11-04-places-variants/compare.py BEFORE AFTER /tmp/vive-five --cc clang --rounds 18
python3 benchmarks/results/2026-11-05-core-idioms/ports.py BEFORE AFTER /tmp/vive-ports --cc clang
```

To replay historical bounds decisions, use a disposable checkout of the new revision. Restore `core/Vive/Core/ByteMargins.lean`, `core/Vive/Core/Optimize/FixedByteFacts.lean` and `core/Vive/Core/FixedBytePlan.lean` from the baseline with Git. From `core/`, build `Vive.Core.FixedBytePlan` and run `lake env lean --run ../benchmarks/results/2026-11-05-core-idioms/Bounds.lean FILE...`. Run one corpus at a time on tracked `.vive` files with a `bytes.load`, `bytes.read`, `bytes.store` or `bytes.write` instruction. The replay fails if a previously proved byte bound disappears.
