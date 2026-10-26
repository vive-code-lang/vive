# Shared HashMap probe performance

Insertion, replacement and removal use the same in-place probe as shared lookup. On the existing write-heavy lifecycle, the new implementation took 0.948–0.981× the previous time across 4,096 and 65,536 entries in grow and reserve modes. All four interquartile ranges were below 1. At 65,536 entries that lifecycle took 0.998× Rust’s time with normal growth and 0.996× with reserve.

The four large borrowed-query medians were 0.982–1.004× the previous time and all four interquartile ranges crossed 1. They took 1.051–1.164× Rust’s time. The timed intervals include construction, query ownership and destruction. [Borrowed workloads](README.md) · [Write-heavy workload](../owned-collections/README.md)

The current build is `2d480f2` with the map change from `b6fa4fd`. The previous build is `9875811`. Each used its own compiler, stdlib and native runtime. All 1,152 samples matched their independent digest, and all 48 allocation audits matched the expected owner counts with balanced frees. Each row shows median within-block ratios and inclusive quartiles from 24 balanced blocks, four complete lifecycles per sample. [Raw timings](probe-results/timings.tsv) · [Allocation audits](probe-results/allocations.tsv) · [Environment](probe-results/environment.json) · [Runner](compare_probes.py)

| Workload | Entries | Mode | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|
| Borrowed query | 4,096 | Ascending 3/4 hits | 0.985 [0.966–1.029] | 1.210 [1.181–1.232] | 0.873 [0.866–0.885] |
| Borrowed query | 4,096 | Permuted 3/4 hits | 0.992 [0.951–1.017] | 1.297 [1.277–1.318] | 0.885 [0.858–0.931] |
| Borrowed query | 4,096 | Ascending 1/4 hits | 0.973 [0.937–0.986] | 1.252 [1.212–1.284] | 0.868 [0.837–0.883] |
| Borrowed query | 4,096 | Permuted 1/4 hits | 0.989 [0.967–1.015] | 1.329 [1.319–1.372] | 0.879 [0.866–0.918] |
| Borrowed query | 65,536 | Ascending 3/4 hits | 0.993 [0.966–1.026] | 1.111 [1.065–1.153] | 0.569 [0.562–0.594] |
| Borrowed query | 65,536 | Permuted 3/4 hits | 1.004 [0.978–1.031] | 1.051 [1.027–1.089] | 0.574 [0.560–0.587] |
| Borrowed query | 65,536 | Ascending 1/4 hits | 0.987 [0.953–1.030] | 1.164 [1.128–1.186] | 0.559 [0.539–0.567] |
| Borrowed query | 65,536 | Permuted 1/4 hits | 0.982 [0.956–1.010] | 1.060 [1.036–1.110] | 0.547 [0.535–0.558] |
| Write-heavy | 4,096 | Grow | 0.948 [0.923–0.962] | 1.157 [1.132–1.188] | 0.830 [0.810–0.844] |
| Write-heavy | 4,096 | Reserve | 0.953 [0.894–0.970] | 1.157 [1.137–1.181] | 0.697 [0.673–0.711] |
| Write-heavy | 65,536 | Grow | 0.949 [0.916–0.963] | 0.998 [0.977–1.029] | 0.585 [0.568–0.607] |
| Write-heavy | 65,536 | Reserve | 0.981 [0.947–0.991] | 0.996 [0.965–1.012] | 0.566 [0.560–0.583] |
