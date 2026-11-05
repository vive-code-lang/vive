# Borrowed HashMap and HashSet performance

At 65,536 entries the owning map took 1.054–1.166× Rust’s time and the owning set took 0.835–0.894×. Each sample includes building from empty, allocating queries, reading the resident data on hits and destroying the collection. The map reads a whole binding on alternating probes and the value alone on the other probes. The set reads the stored key. [Workload and controls](README.md)

All three implementations use the same deterministic hash. Ten explicit keys, including zero and the largest word, produced the same full hash in Python, Vive, Rust and C++. All 1,152 timed samples matched an independent workload digest. The 48 separate allocation audits checked balanced frees and exactly `3n` two-word map owners or `2n` set owners. [Full hash vectors](results/hashes.tsv) · [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/borrowed-hash/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

Ratios are median paired elapsed times across 24 blocks of four complete lifecycles per sample on CPU 30. Brackets give inclusive quartiles. These measurements used the x86-64-v3 release builds at `9875811`.

| Collection | Entries | Order | Hit fraction | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---:|---|---|
| Map | 4,096 | Ascending | 3/4 | 1.218 [1.186–1.245] | 0.880 [0.858–0.897] |
| Map | 4,096 | Permuted | 3/4 | 1.306 [1.299–1.321] | 0.900 [0.886–0.907] |
| Map | 4,096 | Ascending | 1/4 | 1.266 [1.236–1.280] | 0.883 [0.869–0.899] |
| Map | 4,096 | Permuted | 1/4 | 1.352 [1.336–1.367] | 0.903 [0.883–0.926] |
| Map | 65,536 | Ascending | 3/4 | 1.166 [1.107–1.203] | 0.585 [0.564–0.608] |
| Map | 65,536 | Permuted | 3/4 | 1.054 [1.032–1.134] | 0.580 [0.569–0.598] |
| Map | 65,536 | Ascending | 1/4 | 1.144 [1.120–1.199] | 0.566 [0.557–0.579] |
| Map | 65,536 | Permuted | 1/4 | 1.076 [1.050–1.104] | 0.557 [0.544–0.569] |
| Set | 4,096 | Ascending | 3/4 | 0.774 [0.765–0.779] | 0.449 [0.443–0.462] |
| Set | 4,096 | Permuted | 3/4 | 0.768 [0.761–0.780] | 0.456 [0.443–0.461] |
| Set | 4,096 | Ascending | 1/4 | 0.788 [0.778–0.801] | 0.448 [0.442–0.452] |
| Set | 4,096 | Permuted | 1/4 | 0.782 [0.769–0.797] | 0.449 [0.437–0.453] |
| Set | 65,536 | Ascending | 3/4 | 0.835 [0.791–0.858] | 0.362 [0.352–0.375] |
| Set | 65,536 | Permuted | 3/4 | 0.859 [0.816–0.886] | 0.362 [0.353–0.373] |
| Set | 65,536 | Ascending | 1/4 | 0.894 [0.837–0.919] | 0.358 [0.346–0.375] |
| Set | 65,536 | Permuted | 1/4 | 0.877 [0.855–0.918] | 0.357 [0.351–0.362] |
