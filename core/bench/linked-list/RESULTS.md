# Linked-list performance

The linked-list implementation at `ba030a4` took 1.11–1.15× Rust’s time for the endpoint workload. The split-and-append rotations took 2.55–3.08× Rust’s time. The Vive program moved elements between arenas when splitting or appending. Rust and C++ could relink nodes already in their lists. These timings include initialization, all endpoint or transfer operations, and destruction. [Control sources and workload](README.md) · [Raw timings](results/timings.tsv)

Each ratio is the median of 24 paired blocks. Brackets give the inclusive interquartile range. The run used CPU 30 and four complete lifecycles per sample with all six method orders represented four times. The compile and timing harness is `38fa3de`. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

| Workload | Entries | Mode | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Ends | 4,096 | Back then forward | 1.112 [1.105–1.141] | 0.943 [0.923–0.961] |
| Ends | 4,096 | Alternating then reverse | 1.110 [1.082–1.133] | 0.926 [0.902–0.946] |
| Ends | 65,536 | Back then forward | 1.150 [1.085–1.204] | 1.002 [0.985–1.014] |
| Ends | 65,536 | Alternating then reverse | 1.151 [1.101–1.219] | 0.966 [0.951–1.001] |
| Transfer | 4,096 | Split at one quarter | 2.743 [2.687–2.875] | 2.461 [2.393–2.534] |
| Transfer | 4,096 | Split at three quarters | 2.548 [2.476–2.612] | 2.175 [2.137–2.223] |
| Transfer | 65,536 | Split at one quarter | 3.085 [2.953–3.223] | 2.745 [2.674–2.933] |
| Transfer | 65,536 | Split at three quarters | 2.947 [2.792–3.048] | 2.525 [2.406–2.594] |

All 24 separate allocation audits balanced. Each endpoint arm made 6,144 or 98,304 two-word payload allocations. Each transfer arm made 4,096 or 65,536. The allocation counts exclude successful in-place or relocating resizes from the fresh-allocation column; the raw table records resizes separately.
