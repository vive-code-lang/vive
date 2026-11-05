# Curated performance comparison

The [measured suite](https://github.com/vive-code-lang/vive/blob/734896f53f3a977176e3ecdd132c970adb770a4c/benchmarks/suite.toml) contains 32 native cases. Each machine compiled fresh native products from the same portable inputs and checked all 128 case and arm combinations. Two seeds then ran eight paired blocks per case, for 4,096 timed observations across both hosts.

| Host | Native tools | Prepared run, seed A | Prepared run, seed B |
|---|---|---:|---:|
| Apple M5 Max, arm64 | Apple Clang/clang++ 21.0.0, rustc 1.96.0 | 3.11 s | 3.07 s |
| Intel Xeon Platinum 8573C, x86-64 | Clang/clang++ 18.1.3, rustc 1.97.1 | 2.64 s | 2.62 s |

The before compiler is `b5df8260c` and the after compiler is `c6014b6e7`. Both generated the 27 kernels from the same sources. The Xeon timed the native driver on logical CPU 32. With both compiler executables already available, fresh native preparation, compilation and correctness checks took 30.91 s on the M5 development checkout. Compiling and checking the portable inputs on the Xeon took 8.94 s.

| Host | Baseline for post-unification Vive | Faster | Slower | Unresolved |
|---|---|---:|---:|---:|
| M5 Max | Pre-unification Vive | 0 | 0 | 32 |
| M5 Max | Clang++ | 11 | 8 | 13 |
| M5 Max | Rust | 5 | 14 | 13 |
| Xeon | Pre-unification Vive | 1 | 2 | 29 |
| Xeon | Clang++ | 13 | 10 | 9 |
| Xeon | Rust | 8 | 14 | 10 |

The table uses `bench compare --minimum-effect 0.05`. A case needs a qualifying median shift and a 95% median interval that excludes parity in the same direction in both seeds. The [case-by-case ratios and intervals](comparisons.tsv) preserve the result for every baseline. Different cases time different units of work.

On the Xeon, the PCM copy took 37.96× its pre-unification time in both seeds. Canonical last-writer-wins field encoding took 1.12× and 1.14×, and the 16-field index-order decision took 0.66× in both. On the fresh M5 products, all 32 pre/post comparisons were unresolved at the same threshold. Earlier screens on saved products also flagged compaction on the Xeon and index ordering on the M5. Those host and case combinations were unresolved in this fresh-build comparison.

All eight scoped studies and the four-way HTTP replication smoke passed through the published dispatcher. The eight prepared measurement commands totaled 10.71 s across independent invocations. Replication took 6.11 s. Each [study row](studies.tsv) identifies the timed boundary and the checked result.

## Reproduce the comparisons

```sh
cd benchmarks/results/2026-11-02-curated
../../bench compare m5-20261102.json.gz m5-7112026.json.gz --baseline before --minimum-effect 0.05
../../bench compare xeon-20261102.json.gz xeon-7112026.json.gz --baseline cpp --minimum-effect 0.05
```

Use `--baseline rust` for the Rust comparison. The four report files include the arm order, call counts, native timings, tool versions and compiler revisions. [M5 seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-curated/m5-20261102.json.gz) · [M5 seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-curated/m5-7112026.json.gz) · [Xeon seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-curated/xeon-20261102.json.gz) · [Xeon seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-curated/xeon-7112026.json.gz)
