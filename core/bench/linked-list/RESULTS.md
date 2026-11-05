# Linked-list performance

At `63e6e2c`, split and append transfer the shorter segment. The rotation workload took 34–49% less time than the previous Vive binary in the same blocks. It took 1.55–1.70× Rust’s time. The endpoint workload took 1.09–1.16× Rust’s time. Its Vive/previous interquartile interval spans 1 in all four cases. [Workloads](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/linked-list/results/shorter-side/timings.tsv)

Each of 24 blocks contains all four arms with four whole lifecycles per sample. Each arm order occurs once per case. The previous arm is the frozen executable at `38fa3de`. All 24 fresh allocation audits balanced with the same true two-word payload counts. [Environment](results/shorter-side/environment.json) · [Allocation audits](results/shorter-side/allocations.tsv)

| Workload | Entries | Mode | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|
| Ends | 4,096 | Back then forward | 1.002 [0.987–1.028] | 1.124 [1.105–1.140] | 0.947 [0.934–0.969] |
| Ends | 4,096 | Alternating then reverse | 1.008 [0.982–1.019] | 1.092 [1.056–1.140] | 0.924 [0.913–0.953] |
| Ends | 65,536 | Back then forward | 0.985 [0.965–1.025] | 1.160 [1.114–1.208] | 0.985 [0.937–1.016] |
| Ends | 65,536 | Alternating then reverse | 0.996 [0.942–1.014] | 1.146 [1.104–1.186] | 0.971 [0.925–0.991] |
| Transfer | 4,096 | Split at one quarter | 0.552 [0.545–0.567] | 1.551 [1.518–1.576] | 1.339 [1.315–1.373] |
| Transfer | 4,096 | Split at three quarters | 0.660 [0.643–0.672] | 1.704 [1.679–1.772] | 1.450 [1.419–1.514] |
| Transfer | 65,536 | Split at one quarter | 0.515 [0.489–0.538] | 1.589 [1.547–1.653] | 1.398 [1.343–1.476] |
| Transfer | 65,536 | Split at three quarters | 0.556 [0.522–0.570] | 1.616 [1.566–1.682] | 1.368 [1.293–1.481] |

## Initial release

The linked-list implementation at `ba030a4` took 1.11–1.15× Rust’s time for the endpoint workload. The split-and-append rotations took 2.55–3.08× Rust’s time. The Vive program moved elements between arenas when splitting or appending. Rust and C++ could relink nodes already in their lists. These timings include initialization, all endpoint or transfer operations, and destruction. [Control sources and workload](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/linked-list/results/timings.tsv)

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
