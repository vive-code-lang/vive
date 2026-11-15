# Reusing checked value-parameter bodies in Surface exports

Three native UTF-8 exports reach the same checked provider. Core already expands a `val` parameter into a retained incoming slot and private storage when checking source. The native specialization step still cloned and rechecked every reachable procedure when even one had a value parameter. Reusing these checked instructions cut CPU for the complete UTF-8 export by 11.5% and 13.2% in two schedules on an Apple M5 Max. The existing generic, key-operation, tabulation, byte-map and method specialization paths retain their own admission rules. [Core change](https://github.com/vive-code-lang/vive/commit/6465a1dcba40be242adb500201790a3604322515)

The Surface input was the original `library-provider/utf8.vive` caller with `surface/std/utf8.vive` and checked provider `core/std/utf8.vive`. The shipping provider preparation admitted `validate`, `window` and `valid` with `--calls shared`, `--core-query compiled` and by-value C exports. Two Source-only controls came from the [earlier group comparison](../2026-11-15-surface-native-groups-lto/README.md). This study used source `a4e150c4a` and the M5 binary built with Core’s pinned Lean 4.19. The experimental compiler replaced the single eligibility predicate and linked against the same already-built Lean objects.

## Compile time

Medians in milliseconds. Each schedule randomly orders the stock and experimental compiler in 21 pairs. CPU measures user and system time in the nativeC child. The wall clock spans the fresh compiler process, loading, checking, all export roots and output files. The 95% sign-test intervals use the paired candidate/stock ratios. The laptop also had interactive work running.

| Complete export | Stock CPU → candidate, A | CPU ratio [95%], A | Stock CPU → candidate, B | CPU ratio [95%], B |
| --- | ---: | ---: | ---: | ---: |
| UTF-8, 3 roots | 35.78 → 31.56 | .885 [.841, .934] | 34.69 → 30.59 | .868 [.848, .891] |
| Ordered search, 3 roots | 23.55 → 23.58 | .985 [.955, 1.023] | 23.05 → 23.13 | 1.013 [.995, 1.047] |
| AV1, 2 roots | 29.80 → 29.66 | 1.003 [.963, 1.023] | 29.31 → 29.83 | .997 [.967, 1.032] |

UTF-8 wall time went from 44.26 to 40.65 ms in A and 43.18 to 38.78 ms in B. On the single `validate` root, stock took 26.30 ms CPU and the change took 24.54 ms. Surface’s preceding compiled-provider preparation took 806.1 ms [802.7, 814.0] in nine fresh staged directories. Its separately invoked Core check took 44.0 ms [43.3, 47.9]. The compiler result above covers only `nativeC export-many`.

Both compilers produced byte-identical C and generated headers across all eight Surface roots. The linked consumers passed the original UTF-8 result, window/trap and canary controls and the #407 media/search caller checks. Core’s original scalar input receiver passed its reference, native, foreign, by-value aliasing, recursive calls and failure cases. A monomorphic version of the staged-result spec client and its unchanged generic control returned the expected output on eight inputs each, including wrapped arithmetic and failed callees. The experiment measured compiler time. It did not time executable runtime or incremental rebuilds.

## What remains in #226

| Surface input | Optimizer body visits | Distinct concrete source instances | Checked instructions visited / distinct |
| --- | ---: | ---: | ---: |
| UTF-8, 3 roots | 24 | 12 | 710 / 348 |
| Ordered search, 3 roots | 6 | 6 | 466 / 466 |
| AV1, 2 roots | 3 | 3 | 460 / 460 |

The six shared UTF-8 instances are `utf8_validate`, `borrowed_prefix`, `utf8_window`, `utf8_complete_window`, `word_byte_at_least_lanes` and `word_byte_equal_lanes`. Across these measured roots, each instance had identical checked instructions, retained input positions, procedure effects, rewritten instructions and bounds bitmaps. Search’s three generated helpers share a spelling but have separate file-scoped Core identities. The same numeric symbol can also identify different procedures across roots: before the change, `__vive_proc_1` had 27 checked instructions under `validate` and 52 under `valid`.

A compiled probe timed the existing early rewrite serially. Counting each already-verified instance only once saved a paired 1.59 ms [1.40, 1.73] on UTF-8. Restricting reuse to procedures without calls saved 0.45 ms [0.34, 0.77]. The full serial optimizer cost 6.37 ms in this probe. The controls’ paired intervals included zero. These phase clocks estimate the maximum savings from skipping duplicate work. Production runs the optimizer with each root’s own inputs, effects, grants and placement. The observed gain comes from avoiding redundant specialization before those decisions. Future reuse would need a stable concrete identity and the actual callee facts the pass consumes. Comparing whole procedure graphs to construct cache keys could cost more than this remaining phase.

## Replay

The [private evidence asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-provider-export-20261115.tar.gz) contains the materialized observations, raw paired samples, both sets of generated C and headers, study probes, frozen selections and held-out expectations. The [existing Core receiver](../../../core/bench/scalar-inputs/check.py) accepts a path to either native compiler.

```sh
python3 scripts/artifacts.py restore surface-provider-export --from release
python3 benchmarks/results/2026-11-15-surface-provider-export/read.py .research-cache/evidence/pattern-in-scope/surface-provider-export-20261115
```

The release archive is 62,235 bytes. A fresh project restore verified all 67 members (745,756 uncompressed bytes), and the saved reader reproduced the original counts and paired clock report byte for byte.
