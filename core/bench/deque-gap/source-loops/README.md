# Deque growth with ordinary checked loops

In `fc13a806`, the native compiler emits the individual checked reserve and move operations for the sparse gap procedure. In `a681833`, it recognized that entire procedure and substituted a C bulk-shift implementation. The comparison uses those exact builds with the same deque workload and x86-64-v3 compiler flags. The earlier [bulk-path results](../CHECKED-GROWTH.md) describe their original compiler.

The ratios below are median within-block times with inclusive interquartile ranges. Each observation measures four complete container lifecycles. Lower values favor the ordinary loop.

| Workload | Elements | Head | Ordinary/bulk | Ordinary/Rust | Ordinary/C++ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Repeated growth | 4,096 | — | 1.114 [1.105, 1.125] | 1.187 [1.172, 1.198] | 1.121 [1.103, 1.139] |
| Repeated growth | 65,536 | — | 1.130 [1.096, 1.154] | 1.248 [1.185, 1.295] | 1.095 [1.073, 1.127] |
| Owned pairs | 4,096 | 0 | 1.005 [0.994, 1.030] | 1.091 [1.067, 1.112] | 1.068 [1.062, 1.104] |
| Owned pairs | 4,096 | ¼ | 1.003 [0.995, 1.023] | 1.152 [1.142, 1.171] | 1.228 [1.206, 1.235] |
| Owned pairs | 4,096 | ½ | 1.008 [1.001, 1.015] | 1.124 [1.112, 1.135] | 1.275 [1.261, 1.291] |
| Owned pairs | 4,096 | ¾ | 1.004 [0.987, 1.024] | 1.142 [1.118, 1.155] | 1.197 [1.184, 1.215] |
| Owned pairs | 65,536 | 0 | 1.004 [0.990, 1.030] | 1.075 [1.053, 1.118] | 1.151 [1.120, 1.194] |
| Owned pairs | 65,536 | ¼ | 1.011 [0.992, 1.027] | 1.202 [1.156, 1.235] | 1.003 [0.964, 1.029] |
| Owned pairs | 65,536 | ½ | 1.010 [0.990, 1.038] | 1.150 [1.118, 1.183] | 1.080 [1.049, 1.105] |
| Owned pairs | 65,536 | ¾ | 1.002 [0.983, 1.024] | 1.143 [1.116, 1.168] | 1.079 [1.057, 1.097] |
| Words | 4,096 | 0 | 1.804 [1.780, 1.837] | 1.891 [1.799, 1.921] | 1.494 [1.424, 1.536] |
| Words | 4,096 | ¼ | 1.927 [1.866, 1.954] | 2.449 [2.367, 2.509] | 1.707 [1.616, 1.817] |
| Words | 4,096 | ½ | 2.021 [1.985, 2.047] | 2.339 [2.264, 2.419] | 1.684 [1.643, 1.761] |
| Words | 4,096 | ¾ | 2.106 [2.074, 2.171] | 2.542 [2.510, 2.568] | 1.710 [1.616, 1.771] |
| Words | 65,536 | 0 | 1.759 [1.728, 1.770] | 1.928 [1.892, 1.954] | 1.835 [1.764, 1.896] |
| Words | 65,536 | ¼ | 1.809 [1.780, 1.831] | 2.394 [2.373, 2.456] | 1.712 [1.679, 1.757] |
| Words | 65,536 | ½ | 1.923 [1.880, 1.960] | 2.199 [2.154, 2.290] | 1.932 [1.906, 2.002] |
| Words | 65,536 | ¾ | 2.006 [1.960, 2.062] | 2.394 [2.333, 2.414] | 2.108 [2.020, 2.199] |

At 65,536 words the ordinary loop takes 1.759–2.006× the historical bulk path and 1.928–2.394× Rust. The zero-head case skips relocation but still regresses. Clang 18 reports an inlining cost of 370 for `deque_push_back` against a threshold of 325 in the ordinary word workload. It emits the push out of line. The owner workloads take 1.002–1.011× the bulk path at 65,536 elements, and repeated growth takes 1.130×.

All 432 blocks have matching digests and cover the 24 four-arm orders once per workload on CPU 30. All 72 separate allocator audits balance. The native C allocator, scalar slot operations and target compiler remain part of the measured execution.

[Timing rows](timings.tsv) · [Allocator counters](allocations.tsv) · [Environment](environment.json) · [Process ledger](dispatch.jsonl.gz)
