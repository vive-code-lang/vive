# Checked difference analysis on Apple M5 Max

Core `04f71b3a4` and `80b8baea1` compiled identical inputs. On each of two seeds the study ran 32 balanced before/after pairs. The isolated native Lean clock excludes source checking and word propagation. It includes the bounds planner and collection of the checked PCs it proves. The complete C-export clock includes startup, admission, all passes and rendering. [Runner and commands](../../studies/core/range_planning/README.md#unsigned-distance-analysis)

The cost columns give the two seeds in order. Time differences and percentage changes use paired medians. The before/after proof counts are for the isolated planner. Production skips sites already resolved by other analyses.

| Case | Checks proved, before → after | Projected edges / block visits | Added pass time | Complete C export change |
| --- | ---: | ---: | ---: | ---: |
| `record-field` | 3 → 3 | 20 / 15 | +3.59 µs / +3.58 µs | -0.7% / -0.5% |
| `record-margin` | 1 → 1 | 17 / 13 | +2.89 µs / +2.89 µs | -1.4% / +0.8% |
| `weakening-loop` | 0 → 0 | 13 / 21 | -72.45 µs / -72.06 µs | -3.2% / -2.0% |
| `word-only` | 0 → 0 | 0 / 0 | +0.05 µs / +0.06 µs | -2.8% / +0.8% |
| `chained-field` | 0 → 1 | 14 / 11 | +13.64 µs / +13.61 µs | +0.8% / -2.2% |
| `limited-loop` | 2 → 2 | 24 / 32 | +28.87 µs / +28.90 µs | +0.4% / -0.4% |
| `png-copy` | 2 → 2 | 19 / 26 | +11.81 µs / +11.81 µs | +2.0% / +0.7% |

The branch-selected limit costs about 29 µs more per pass and the PNG copy helper about 12 µs more. Widening the shrinking loop to its requested width cut about 72 µs per pass and retained the runtime check. The two complete-export cohorts showed no repeatable change whose 95% median-ratio interval excluded one in both runs. [Raw observations A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-difference-solver/gaps-20261102.json.gz) · [Raw observations B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-difference-solver/gaps-7112026.json.gz)

## Side-by-side proof coverage

The retirement audit ran the two planners on the same word-normalized checked procedures. Across 17,388 indexed access occurrences, the former planner proved 299 and the shared solver proved 3,275. Every former proof survived. The 2,976 gains include word accesses and literal byte offsets in addition to dynamic byte accesses. Imported procedures can occur in several loaded sources, and some sites are already covered by cheap passes in the complete compiler. [Changed PCs](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-difference-solver/changed-sites.tsv.gz)

The source set comprised the checked optimizer fixture, the two remaining-length fixtures, and the `.vive` files in `benchmarks/cases` and `ports`. Core loaded 547 of the 565 inputs. The other 18 were Surface sources, intentionally rejected fixtures, or historical inputs with unavailable imports. Both planners coexist at `532ed1aa6`. Build Core there and run the probe with `lake env lean --run /path/to/Shadow.lean FILE ...` from its Core directory, passing the inputs from `80b8baea1`. [Audit probe](Shadow.lean)

The complete Core build and Lean axiom audit passed. The integration fixtures matched 4,727 reference frames, 14,181 native padded frames and 795 safe Rust cases. The remaining-length and PNG checks matched 5,172 native return, output, region and canary combinations. All 32 maintained four-way benchmarks passed. Three of 27 kernels emitted different C (owned hash map, owned hash set and DefraDB LWW field), and all 27 Clang objects were byte-identical between Vive revisions.
