# Moving the shorter wrapped segment

The `3f3a77d` deque doubles before moving the shorter end of a full ring using ordinary checked `slots.move` instructions. The `fc13a806` comparison uses the whole suffix and the ordinary sparse-gap loop. Both builds use normal Clang 18 flags. Other compiler changes between those commits include byte-prefix handling. For these three clients, the release application objects’ machine instructions match the frozen shorter-ring source built with the `fc13a806` compiler.

The table gives the median within-block wall-time ratio and its inclusive interquartile range. Each sample covers four complete construction, rotation, growth, drain and destruction lifecycles. Lower values favor the shorter-segment deque.

| Workload | Elements | Head | Vive/fc13a806 | Vive/Rust | Vive/C++ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Repeated growth | 4,096 | — | 0.881 [0.850, 0.902] | 1.032 [0.998, 1.058] | 0.966 [0.948, 0.994] |
| Repeated growth | 65,536 | — | 0.859 [0.839, 0.892] | 1.056 [1.020, 1.085] | 0.943 [0.905, 0.973] |
| Owned pairs | 4,096 | 0 | 0.876 [0.851, 0.904] | 0.970 [0.945, 1.005] | 0.960 [0.946, 0.985] |
| Owned pairs | 4,096 | ¼ | 0.846 [0.808, 0.865] | 0.969 [0.947, 1.001] | 1.049 [1.026, 1.074] |
| Owned pairs | 4,096 | ½ | 0.877 [0.861, 0.901] | 0.972 [0.953, 1.016] | 1.112 [1.087, 1.144] |
| Owned pairs | 4,096 | ¾ | 0.861 [0.826, 0.886] | 0.987 [0.948, 1.026] | 1.034 [0.993, 1.064] |
| Owned pairs | 65,536 | 0 | 0.898 [0.864, 0.941] | 0.965 [0.938, 1.000] | 1.026 [1.000, 1.061] |
| Owned pairs | 65,536 | ¼ | 0.851 [0.822, 0.881] | 0.981 [0.945, 1.025] | 0.816 [0.801, 0.848] |
| Owned pairs | 65,536 | ½ | 0.878 [0.867, 0.895] | 0.972 [0.939, 1.027] | 0.896 [0.865, 0.941] |
| Owned pairs | 65,536 | ¾ | 0.871 [0.847, 0.886] | 0.988 [0.980, 1.023] | 0.935 [0.903, 0.956] |
| Words | 4,096 | 0 | 0.627 [0.606, 0.642] | 1.162 [1.126, 1.224] | 0.929 [0.825, 1.005] |
| Words | 4,096 | ¼ | 0.497 [0.487, 0.506] | 1.234 [1.200, 1.285] | 0.894 [0.850, 1.020] |
| Words | 4,096 | ½ | 0.590 [0.556, 0.607] | 1.388 [1.333, 1.459] | 0.957 [0.924, 1.097] |
| Words | 4,096 | ¾ | 0.566 [0.542, 0.577] | 1.428 [1.362, 1.486] | 0.975 [0.874, 1.015] |
| Words | 65,536 | 0 | 0.602 [0.595, 0.614] | 1.168 [1.096, 1.183] | 1.113 [1.090, 1.147] |
| Words | 65,536 | ¼ | 0.504 [0.492, 0.517] | 1.234 [1.193, 1.263] | 0.897 [0.878, 0.918] |
| Words | 65,536 | ½ | 0.589 [0.573, 0.597] | 1.294 [1.253, 1.325] | 1.161 [1.096, 1.193] |
| Words | 65,536 | ¾ | 0.566 [0.548, 0.579] | 1.355 [1.304, 1.392] | 1.152 [1.107, 1.190] |

At 65,536 words the shorter-segment deque takes 0.504–0.602× the prior time. Its four medians remain 1.168–1.355× Rust’s and every interquartile range is above parity. At 65,536 owning pairs the medians are 0.965–0.988× Rust’s, and every interquartile range crosses parity. Repeated growth of owned records takes 1.056× Rust’s time. The zero-head word case skips relocation in both versions. Clang inlines the shorter-source push and leaves the prior push out of line.

The 432 blocks cover all 24 arm orders in each workload on CPU 30. All digests agreed. All 72 allocation audits balanced and the two Vive arms match in every cell. The launch ledger covers the Python driver’s direct children, including 1,728 timed invocations.

[Timing rows](timings.tsv) · [Allocator counters](allocations.tsv) · [Environment](environment.json) · [Process ledger](dispatch.jsonl.gz) · [Earlier source baseline](../source-loops/README.md)
