# Shared endpoints on prepared owner slices

Both frozen Core compilers matched the historical instruction count and result for all twelve combinations of endpoint operation and input tape. Clang++ and Rust matched each other on every tape. Each interval performed 4,096 queries. The driver checked all 2,145 pointer ranges before entering the mark.

| Operation and tape | Historical Vive | Frozen before | Frozen after | Clang++ | Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| First, empty | 65,873 | 65,873 | 65,873 | 65,873 | 65,873 |
| First, singleton | 74,065 | 74,065 | 74,065 | 78,161 | 78,161 |
| Last, mixed | 90,129 | 90,129 | 90,129 | 90,321 | 90,321 |
| Empty query, alternating | 57,682 | 57,682 | 57,682 | 57,682 | 57,682 |

The original captures at `da751d083`, `7c01d65aa` and `940960139` record three separate runs with 72 distinct child processes. They contain the same checked program, the same 24 instruction counts and the same independently verified digest frames. A transferred selection of 74 files matches the canonical capture byte for byte. One fresh C78 rebuild from public compiler sources reproduced the complete checked C unit and the three linked endpoint functions from every original run.

On the Intel Xeon Platinum 8573C with four worker CPUs and prepared products, the default historical selection took 0.51 seconds for six marked children. All twelve tapes took 1.53 seconds against Rust. The full frozen comparison took 2.94 seconds for 48 marked children. These are Callgrind instruction measurements over the prepared query loop. [Runner and source](../../studies/stdlib/slice_endpoints/README.md) · [All frames and compiled-symbol comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/shared-slice-endpoints.json.gz)
