# Ordered collection performance

At `73f1feb`, the largest key in a node is compared first. On the ordered-map workload, Vive took 0.990× Rust’s time at 4,096 entries and 0.948× at 65,536. With permuted keys it took 1.393× and 1.444×. The permuted set took 1.558× and 1.643×. [Workloads](README.md) · [Raw measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/ordered/results/node-scan/timings.tsv)

Each of 24 blocks runs four complete lifecycles with all four arms, with each possible arm order represented once. The previous arm is the unchanged Vive executable from `407bc7e`. Rust and C++ use the same controls as the initial release. All 24 fresh allocation audits balanced and the map arms physically allocated the same number of two-word payloads. [Allocation audits](results/node-scan/allocations.tsv) · [Environment](results/node-scan/environment.json)

| Collection | Entries | Order | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|
| Map | 4,096 | Ordered | 0.728 [0.718–0.755] | 0.990 [0.970–1.029] | 1.214 [1.195–1.240] |
| Map | 4,096 | Permuted | 0.981 [0.962–0.996] | 1.393 [1.331–1.426] | 1.635 [1.536–1.692] |
| Map | 65,536 | Ordered | 0.725 [0.700–0.741] | 0.948 [0.913–0.963] | 0.726 [0.698–0.748] |
| Map | 65,536 | Permuted | 0.978 [0.970–1.005] | 1.444 [1.418–1.478] | 1.324 [1.298–1.342] |
| Set | 4,096 | Ordered | 0.651 [0.630–0.663] | 1.023 [0.984–1.037] | 1.265 [1.229–1.296] |
| Set | 4,096 | Permuted | 0.945 [0.912–0.959] | 1.558 [1.514–1.582] | 1.911 [1.866–1.947] |
| Set | 65,536 | Ordered | 0.672 [0.652–0.703] | 1.134 [1.109–1.197] | 0.809 [0.775–0.854] |
| Set | 65,536 | Permuted | 0.960 [0.941–0.975] | 1.643 [1.576–1.687] | 1.797 [1.752–1.848] |

On ordered input the node check reduced complete map time by 27–28% and set time by 33–35% against the previous Vive binary in the same blocks. For the large permuted map, the middle half of the paired ratios spans 0.970–1.005. The workloads use word keys and measure the entire lifecycle.

## Initial release

The checked implementation at `8582784` took 1.28–1.48× Rust's time for the complete map workload and 1.57–1.72× for the set. C++ was faster in seven of eight cases. The large ordered map had a paired median ratio of 0.998 against C++, with an interquartile interval of 0.968–1.013. [Workloads and reproduction](README.md) · [Timing samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/ordered/results/timings.tsv)

Each ratio is the median of 24 same-block elapsed-time ratios. Brackets give the 25th and 75th percentiles. Lower favors Vive. The harness at `407bc7e` used CPU 30, four whole lifecycles per sample, Clang 18 for Vive and C++ and Rust 1.88.0. All used x86-64-v3 on an Intel Xeon Platinum 8573C. [Environment](results/environment.json)

| Collection | Entries | Insertion order | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Map | 4,096 | Ordered | 1.346 [1.330–1.368] | 1.653 [1.629–1.716] |
| Map | 4,096 | Permuted | 1.450 [1.408–1.471] | 1.677 [1.656–1.692] |
| Map | 65,536 | Ordered | 1.278 [1.229–1.302] | 0.998 [0.968–1.013] |
| Map | 65,536 | Permuted | 1.476 [1.443–1.514] | 1.321 [1.296–1.336] |
| Set | 4,096 | Ordered | 1.568 [1.544–1.589] | 1.967 [1.932–2.004] |
| Set | 4,096 | Permuted | 1.688 [1.673–1.708] | 2.034 [2.003–2.050] |
| Set | 65,536 | Ordered | 1.721 [1.666–1.751] | 1.201 [1.166–1.219] |
| Set | 65,536 | Permuted | 1.711 [1.655–1.736] | 1.863 [1.810–1.894] |

Every implementation allocated and released 6,144 two-word payloads at 4,096 entries and 98,304 at 65,536. The Vive set made three initial allocations and 30 or 42 successful resizes. The Rust set allocated 591–681 or 8,063–10,922 nodes, depending on insertion order. C++ allocated once per inserted key. Counts include the full lifecycle and all audited frees balanced. The timings include searches, tree updates, and destruction. They do not isolate the cost of any one operation. [Allocation counts](results/allocations.tsv)
