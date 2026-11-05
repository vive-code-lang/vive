# Word sort source treatments and cached-key owning sorts

The two owning panels reproduce all 70 original marked instruction counts. The seven scoped-word panels reproduce all 560. The source-built full selections check 1,498 marked observations, including Clang++, Rust and the two shipping Vive compilers. The warmed defaults check 49 observations across nine commands.

## Scoped words

Each row uses 65,536 almost-sorted ascending words with adjacent swaps every 32 elements and requests descending order. The table counts instructions inside the sort. The shipping columns use the corresponding historical library source.

| Treatment | Historical Vive | Before | After | Clang++ | Rust 1.88 |
|---|---:|---:|---:|---:|---:|
| current-median | 49.73 M | 29.49 M | 29.49 M | 5.86 M | 10.25 M |
| relative-median | 29.49 M | 29.49 M | 29.49 M | 5.86 M | 10.25 M |
| oriented | 1.13 M | 1.13 M | 1.13 M | 5.86 M | 10.25 M |
| typed-adaptive | 29.44 M | 20.52 M | 20.52 M | 5.86 M | 10.25 M |
| typed-median | 49.73 M | 29.49 M | 29.49 M | 5.86 M | 10.25 M |
| typed-repair | 32.89 M | 19.88 M | 19.88 M | 5.86 M | 10.25 M |
| typed-wide | 31.78 M | 18.52 M | 18.52 M | 5.86 M | 10.25 M |

All 280 paired pre/post word-sort observations match exactly. Clang produces identical pre/post objects for both directions on all seven sources. The historical reissues also produce fourteen identical objects when compared with recompiling the archived C. Ten emitted C units match literally. The remaining four differ only in the failure destination for remainder by the constant 97, which Clang removes.

The median and relative-median experiments use the same checked library source. Their historical issuers produce different range checks, and the full marked replays preserve that difference. For the 4,096-word scattered ascending case the original median issuer uses 1,614,121 Ir and the relative issuer uses 985,889. Both shipping issuers use 985,889. The oriented treatment changes the source itself. [Mixed-input sort investigation](https://github.com/vive-code-lang/vive/issues/220) · [Full scoped-word observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/scoped-word-sort-marks.json.gz)

## Owning cached-key sort

Six of the seven owning shapes have identical pre/post counts in both panels. On 65,536 rising-then-falling elements, each pre-unification product uses 5,538,496 Ir and each post-unification product uses 5,407,424. The post-unification emitter removes redundant checked stores in the cached-child worker. All 131,072 saved instructions occur in `vv_p_3`. Its text shrinks from 2,933 to 2,869 bytes. Putting the pre-unification `Words_cached_child.o` into the post-unification product restores all seven pre-unification counts in both panels.

The original Clang++ products load libstdc++ ahead of libm. Matching that link order removes 50 dynamic-loader instructions from the first marked call and reproduces all fourteen archived Clang++ observations. [Full owning observations and object substitution](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/owning-cached-sort-marks.json.gz) · [Run individual source treatments](../../../../studies/stdlib/sort_marks/README.md)
