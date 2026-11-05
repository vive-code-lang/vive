# Lazy set algebra performance

At `90d344a`, with 65,536 keys per input and seven eighths of the keys common to both sets, Vive took 0.94–1.03× Rust’s time across the four operations. With only one eighth in common it took 1.06–1.22× Rust’s time. Symmetric difference on the low-overlap sets was the slowest relative to Rust. These timings include constructing and destroying both inputs, traversing the selected operation and observing every result. [Workload and controls](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/set-algebra/results/timings.tsv)

All 384 paired blocks matched the independent set oracle. Each cell used all six arm orders four times with four complete lifecycles per sample. The 48 allocation audits balanced and counted two independent 16-byte keys per input position. Brackets show inclusive interquartile ranges of within-block ratios. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

| Entries | Operation | Key overlap | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Union | 7/8 | 1.134 [1.116–1.147] | 0.544 [0.537–0.558] |
| 4,096 | Union | 1/8 | 1.202 [1.172–1.227] | 0.586 [0.572–0.597] |
| 4,096 | Intersection | 7/8 | 1.101 [1.086–1.127] | 0.524 [0.516–0.539] |
| 4,096 | Intersection | 1/8 | 1.069 [1.050–1.096] | 0.504 [0.488–0.521] |
| 4,096 | Difference | 7/8 | 1.030 [1.015–1.057] | 0.494 [0.484–0.508] |
| 4,096 | Difference | 1/8 | 1.116 [1.107–1.125] | 0.529 [0.523–0.536] |
| 4,096 | Symmetric difference | 7/8 | 1.077 [1.023–1.096] | 0.504 [0.478–0.517] |
| 4,096 | Symmetric difference | 1/8 | 1.223 [1.210–1.233] | 0.573 [0.564–0.583] |
| 65,536 | Union | 7/8 | 1.029 [1.010–1.075] | 0.497 [0.490–0.515] |
| 65,536 | Union | 1/8 | 1.166 [1.120–1.214] | 0.503 [0.490–0.522] |
| 65,536 | Intersection | 7/8 | 1.013 [0.982–1.062] | 0.498 [0.489–0.512] |
| 65,536 | Intersection | 1/8 | 1.056 [1.015–1.106] | 0.461 [0.435–0.476] |
| 65,536 | Difference | 7/8 | 0.938 [0.908–0.977] | 0.479 [0.464–0.494] |
| 65,536 | Difference | 1/8 | 1.111 [1.064–1.185] | 0.490 [0.470–0.508] |
| 65,536 | Symmetric difference | 7/8 | 1.002 [0.968–1.038] | 0.496 [0.481–0.507] |
| 65,536 | Symmetric difference | 1/8 | 1.222 [1.187–1.268] | 0.525 [0.499–0.540] |
