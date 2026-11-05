# HashMap iteration performance

At 65,536 word-valued entries, the dense shared and consuming workloads took 0.855× and 0.660× the time of keyed Vive visits. They took 1.898× and 1.853× Rust’s time. Requesting eight times the entry count increased the scan of vacant buckets. Sparse shared and consuming word workloads took 1.158× and 1.072× keyed visits, and 1.502× and 1.495× Rust. The 1.072× keyed comparison had an IQR of 0.984–1.182.

With separately allocated two-word values, dense shared traversal took 0.929× keyed visits and 1.286× Rust. Dense consuming iteration took 1.040× keyed visits and 1.230× Rust. Both sparse owner cases exceeded 1.8× Rust. Every arm released all original payload allocations. These measurements include construction, value hashing, iteration and destruction. [Client and control definitions](README.md)

The checked iteration source is `90512ab`, the benchmark revision is `3006fd1`, and the keyed control uses `36494b0`. A queued command with a mistyped source label was stopped before it launched a child. The completed driver records the Git-resolved source labels. Each of 16 cells contains all 24 four-arm orders. All 1,536 timed rows and 64 audit rows match original stdout/stderr from the 2,017 recorded benchmark child processes. [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/map-iteration/results/timings.tsv) · [Allocation counts](results/allocations.tsv) · [Environment](results/environment.json) · [Child outputs](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/map-iteration/results/dispatch.jsonl.gz) · [Archive and build](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/map-iteration/results/build.jsonl.gz)

| Value | Entries | Workload | Vive µs/lifecycle | Vive/keyed [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---:|---|---|---|
| owners | 4,096 | Dense shared | 299.6 | 0.993 [0.983, 1.006] | 1.494 [1.467, 1.502] | 0.854 [0.835, 0.866] |
| owners | 4,096 | Dense consume | 252.3 | 1.031 [1.006, 1.049] | 1.357 [1.335, 1.385] | 0.688 [0.675, 0.707] |
| owners | 4,096 | Sparse shared | 581.3 | 1.119 [1.104, 1.142] | 1.406 [1.375, 1.430] | 1.740 [1.694, 1.774] |
| owners | 4,096 | Sparse consume | 511.4 | 1.177 [1.151, 1.193] | 1.287 [1.251, 1.294] | 1.477 [1.452, 1.487] |
| owners | 65,536 | Dense shared | 5462.1 | 0.929 [0.911, 0.954] | 1.286 [1.223, 1.315] | 0.607 [0.598, 0.616] |
| owners | 65,536 | Dense consume | 5007.5 | 1.040 [1.019, 1.100] | 1.230 [1.201, 1.254] | 0.551 [0.538, 0.572] |
| owners | 65,536 | Sparse shared | 17217.8 | 1.089 [1.048, 1.129] | 1.832 [1.758, 2.052] | 2.471 [2.397, 2.658] |
| owners | 65,536 | Sparse consume | 15236.7 | 1.083 [1.018, 1.152] | 1.823 [1.683, 1.882] | 2.215 [2.118, 2.331] |
| words | 4,096 | Dense shared | 100.8 | 0.968 [0.952, 0.982] | 1.850 [1.819, 1.904] | 0.447 [0.442, 0.453] |
| words | 4,096 | Dense consume | 100.4 | 0.771 [0.751, 0.791] | 1.828 [1.791, 1.875] | 0.406 [0.395, 0.413] |
| words | 4,096 | Sparse shared | 301.3 | 1.259 [1.243, 1.266] | 1.629 [1.575, 1.651] | 1.353 [1.328, 1.368] |
| words | 4,096 | Sparse consume | 289.3 | 1.210 [1.183, 1.238] | 1.634 [1.610, 1.652] | 1.301 [1.260, 1.329] |
| words | 65,536 | Dense shared | 1712.2 | 0.855 [0.825, 0.867] | 1.898 [1.867, 1.969] | 0.316 [0.309, 0.321] |
| words | 65,536 | Dense consume | 1658.2 | 0.660 [0.650, 0.678] | 1.853 [1.831, 1.883] | 0.299 [0.296, 0.305] |
| words | 65,536 | Sparse shared | 5673.8 | 1.158 [1.049, 1.227] | 1.502 [1.441, 1.637] | 1.247 [1.174, 1.400] |
| words | 65,536 | Sparse consume | 5267.7 | 1.072 [0.984, 1.182] | 1.495 [1.415, 1.560] | 1.113 [1.062, 1.218] |
