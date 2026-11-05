# Packed byte keys and prefix scan performance

At `a0d0d09`, the 65,536-key index workloads took 0.59–0.73× Rust’s time for sorted insertion and 1.05–1.27× for permuted insertion. The pair workload took 1.19–1.31× Rust’s time at that size. Pairs include two owned conversions, lexicographic comparison, prefix tests in both directions, observation of both full keys and destruction. Index timings include building the entire map, seeking and visiting a bounded prefix or all keys, and destroying the map. [Programs and fixtures](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/packed-bytes/results/timings.tsv)

All 576 paired blocks matched the independent byte oracle. Each cell used 24 blocks, all six arm orders four times, and four complete lifecycles per sample. Ratios are within-block medians with inclusive interquartile ranges. The 72 allocation audits balanced. Vive packed keys into words while the controls allocated exact byte slices, so allocation sizes can differ. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

| Workload | Entries | Key bytes | Order | Visit | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|---|
| Pairs | 4,096 | 7–10 | Sorted | Next key | 1.183 [1.155–1.202] | 1.143 [1.118–1.155] |
| Pairs | 4,096 | 7–10 | Permuted | Next key | 1.187 [1.179–1.213] | 1.152 [1.132–1.175] |
| Pairs | 4,096 | 23–26 | Sorted | Next key | 1.290 [1.271–1.305] | 1.260 [1.243–1.275] |
| Pairs | 4,096 | 23–26 | Permuted | Next key | 1.293 [1.264–1.322] | 1.246 [1.223–1.273] |
| Pairs | 65,536 | 7–10 | Sorted | Next key | 1.194 [1.151–1.227] | 1.167 [1.139–1.198] |
| Pairs | 65,536 | 7–10 | Permuted | Next key | 1.192 [1.111–1.226] | 1.165 [1.088–1.218] |
| Pairs | 65,536 | 23–26 | Sorted | Next key | 1.305 [1.277–1.391] | 1.293 [1.251–1.361] |
| Pairs | 65,536 | 23–26 | Permuted | Next key | 1.281 [1.270–1.312] | 1.262 [1.225–1.309] |
| Index | 4,096 | 7–10 | Sorted | Up to 64 | 0.640 [0.629–0.657] | 0.729 [0.717–0.741] |
| Index | 4,096 | 7–10 | Permuted | Up to 64 | 1.272 [1.249–1.299] | 1.035 [1.019–1.054] |
| Index | 4,096 | 23–26 | Sorted | Up to 64 | 0.728 [0.717–0.742] | 0.758 [0.748–0.771] |
| Index | 4,096 | 23–26 | Permuted | Up to 64 | 1.440 [1.418–1.457] | 1.127 [1.070–1.167] |
| Index | 4,096 | 7–10 | Sorted | All | 0.709 [0.694–0.714] | 0.790 [0.774–0.807] |
| Index | 4,096 | 7–10 | Permuted | All | 1.324 [1.299–1.348] | 1.054 [1.013–1.066] |
| Index | 4,096 | 23–26 | Sorted | All | 0.836 [0.819–0.859] | 0.852 [0.845–0.869] |
| Index | 4,096 | 23–26 | Permuted | All | 1.484 [1.447–1.497] | 1.182 [1.172–1.213] |
| Index | 65,536 | 7–10 | Sorted | Up to 64 | 0.590 [0.580–0.607] | 0.625 [0.610–0.642] |
| Index | 65,536 | 7–10 | Permuted | Up to 64 | 1.048 [1.024–1.082] | 0.826 [0.812–0.842] |
| Index | 65,536 | 23–26 | Sorted | Up to 64 | 0.637 [0.616–0.652] | 0.670 [0.647–0.700] |
| Index | 65,536 | 23–26 | Permuted | Up to 64 | 1.078 [1.046–1.128] | 0.798 [0.775–0.820] |
| Index | 65,536 | 7–10 | Sorted | All | 0.639 [0.621–0.654] | 0.654 [0.637–0.685] |
| Index | 65,536 | 7–10 | Permuted | All | 1.154 [1.127–1.168] | 0.867 [0.847–0.885] |
| Index | 65,536 | 23–26 | Sorted | All | 0.733 [0.697–0.765] | 0.743 [0.725–0.763] |
| Index | 65,536 | 23–26 | Permuted | All | 1.266 [1.249–1.291] | 0.912 [0.893–0.927] |
