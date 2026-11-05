# HashMap entries

On source `e7182ba`, all four arms insert owned bindings, edit or cancel entries, remove every binding in ascending key order and destroy the table. The composed Vive arm uses the same compiler, table and inputs, but calls `map_open` and then `map_insert` for an absent entry. The table gives median within-block elapsed-time ratios and inclusive interquartile ranges. Lower values favor cached Vive entries.

| Elements | Probe hits | Key order | Capacity | Vive/composed | Vive/Rust | Vive/C++ |
| ---: | ---: | --- | --- | ---: | ---: | ---: |
| 4,096 | 75% | Ascending | Grows | 0.982 [0.979, 0.994] | 1.454 [1.435, 1.462] | 0.810 [0.799, 0.837] |
| 4,096 | 75% | Permuted | Grows | 0.983 [0.954, 0.994] | 1.390 [1.375, 1.415] | 0.744 [0.739, 0.754] |
| 4,096 | 75% | Ascending | Reserved | 0.981 [0.967, 0.991] | 1.361 [1.338, 1.386] | 0.701 [0.692, 0.720] |
| 4,096 | 75% | Permuted | Reserved | 0.984 [0.969, 1.001] | 1.349 [1.318, 1.369] | 0.677 [0.667, 0.682] |
| 4,096 | 25% | Ascending | Grows | 0.982 [0.969, 1.002] | 1.432 [1.423, 1.474] | 0.798 [0.791, 0.804] |
| 4,096 | 25% | Permuted | Grows | 0.984 [0.971, 0.996] | 1.427 [1.395, 1.448] | 0.753 [0.734, 0.761] |
| 4,096 | 25% | Ascending | Reserved | 0.974 [0.959, 0.993] | 1.399 [1.376, 1.424] | 0.702 [0.694, 0.710] |
| 4,096 | 25% | Permuted | Reserved | 0.971 [0.957, 0.994] | 1.391 [1.372, 1.436] | 0.674 [0.663, 0.694] |
| 65,536 | 75% | Ascending | Grows | 0.993 [0.967, 1.032] | 1.450 [1.392, 1.474] | 0.600 [0.568, 0.619] |
| 65,536 | 75% | Permuted | Grows | 0.990 [0.975, 1.009] | 1.349 [1.319, 1.372] | 0.534 [0.517, 0.542] |
| 65,536 | 75% | Ascending | Reserved | 0.959 [0.935, 0.998] | 1.402 [1.383, 1.448] | 0.580 [0.565, 0.591] |
| 65,536 | 75% | Permuted | Reserved | 0.968 [0.957, 0.996] | 1.337 [1.316, 1.377] | 0.508 [0.493, 0.514] |
| 65,536 | 25% | Ascending | Grows | 0.988 [0.967, 1.007] | 1.442 [1.400, 1.499] | 0.578 [0.565, 0.588] |
| 65,536 | 25% | Permuted | Grows | 0.987 [0.961, 1.003] | 1.344 [1.290, 1.389] | 0.509 [0.492, 0.527] |
| 65,536 | 25% | Ascending | Reserved | 0.975 [0.950, 0.996] | 1.469 [1.431, 1.512] | 0.563 [0.547, 0.576] |
| 65,536 | 25% | Permuted | Reserved | 0.981 [0.963, 0.995] | 1.376 [1.343, 1.391] | 0.485 [0.481, 0.490] |

At 65,536 entries the cached path takes 0.959–0.993× the composed time. The four reserved-table cells have their upper quartile below parity. In the same workloads Vive takes 1.337–1.469× Rust’s time. The slowest ratio was the reserved, ascending, 25%-hit case at 1.469 [1.431, 1.512]. These measurements include hash-table construction, query and value allocation, replacement, keyed removal and destruction.

Each cell ran all 24 arm orders on CPU 30. Each timed observation includes four complete lifecycles. All 384 blocks produced the independent digest. Every one of the 64 allocation audits balanced, and all arms produced the same expected count of two-word payloads.

[Timing rows](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/map-entry/results/timings.tsv) · [Allocator counters](results/allocations.tsv) · [Environment](results/environment.json) · [Process launch and exit ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/map-entry/results/dispatch.jsonl.gz)
