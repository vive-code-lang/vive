# B-tree entry performance

At 65,536 keys, ascending entry workloads took 0.947–1.053× Rust’s time. Permuting those same keys increased the ratios to 1.366× for one-quarter hits and 1.424× for three-quarters hits. These ratios cover building the map, allocating the probes and replacement values, consuming the entries and freeing them. [Workloads and controls](README.md)

All 576 timed samples matched the Python model. The 24 allocation audits check balanced frees and every expected two-word client allocation, including keys returned by a vacant entry. Each cell is the median of 24 paired blocks, four full lifecycles per sample. Brackets show inclusive interquartile ranges. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/ordered-entry/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

| Hit fraction | Entries | Order | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---:|---|---|---|
| 3/4 | 4,096 | Ascending | 1.065 [1.038–1.080] | 1.092 [1.067–1.133] |
| 3/4 | 4,096 | Permuted | 1.530 [1.487–1.590] | 1.291 [1.220–1.383] |
| 3/4 | 65,536 | Ascending | 1.053 [1.024–1.083] | 0.807 [0.782–0.836] |
| 3/4 | 65,536 | Permuted | 1.424 [1.399–1.439] | 1.114 [1.096–1.137] |
| 1/4 | 4,096 | Ascending | 0.946 [0.918–0.969] | 1.117 [1.089–1.151] |
| 1/4 | 4,096 | Permuted | 1.414 [1.391–1.457] | 1.267 [1.238–1.322] |
| 1/4 | 65,536 | Ascending | 0.947 [0.929–0.979] | 0.693 [0.683–0.703] |
| 1/4 | 65,536 | Permuted | 1.366 [1.349–1.398] | 1.185 [1.164–1.198] |
