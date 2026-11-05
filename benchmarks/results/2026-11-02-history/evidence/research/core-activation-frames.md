# Recursive activation frames with an owning buffer

The frozen Core program alternates between odd and even procedures. Each populated level keeps an owning word buffer alive across the child call and releases it during the return. The independent expected answer is `5 + 10 * (depth / 2) + 7 * (depth % 2)`, using integer division. The six native cases run depths 0, 1, 32, 33, 255 and 1,024 with pre-unification Vive, post-unification Vive, Clang C++ and Rust. The C++ and Rust controls use an external allocator so the compiler preserves the live allocation across each recursive return.

The separate Linux study reconstructs the direct `a255992e6` compiler and the `d5407d8c8` explicit-frame candidate, then includes the two unification issuers and direct and iterative C++/Rust controls. Each arm acquires and releases one data buffer per populated level. The allocation observer covers the warmup and measured calls and excludes the private backing store used to implement the explicit call frames.

| Clang profile, recursive depth | 0 | 1 | 32 | 33 | 255 | 1,024 |
|---|---:|---:|---:|---:|---:|---:|
| Explicit frame / original time | 1.001× | 2.243× | 2.016× | 2.108× | 2.154× | 2.181× |
| Post / pre time | 1.000× | 1.009× | 0.996× | 0.998× | 1.011× | 0.990× |

These ratios use eight paired blocks in the historical diagnostic driver. Its Clang linked text was 817 bytes for the direct original, pre and post products and 1,454 bytes for the explicit-frame candidate. The compiled Core unit alone grew from 197 to 846 text bytes. GCC products, emitted C, object and section sizes and all per-block times are in the raw report.

At depth 25,000 on a 512 KiB native process stack, the explicit-frame candidate and iterative C++/Rust controls returned 125,005. The direct original, both selected Vive issuers and direct C++/Rust controls received `SIGSEGV`. Both C compiler profiles produced the same outcomes. The experiment exposes a tradeoff between bounded native stack use and the cost of building explicit call frames. The separate zero-depth study isolates a public output copy that predates unification. [Scalar output staging](core-activation-output-staging.md)

Use `./benchmarks/bench run 'core-activation-frames-*'` for the ordinary four-arm cohort. `./benchmarks/bench study core-activation-frame-cost -- --help` describes the original issuers, both C compilers, allocation and stack controls. [Raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-activation-frames.json.gz)

The two final Xeon seeds and both M5 seeds each use 12 paired blocks. The zero-depth output-array cost is tracked in [issue #205](https://github.com/vive-code-lang/vive/issues/205).
