# Ordered collection performance

The checked implementation at `8582784` took 1.28–1.48× Rust's time for the complete map workload and 1.57–1.72× for the set. C++ was faster in seven of eight cases. The large ordered map had a paired median ratio of 0.998 against C++, with an interquartile interval of 0.968–1.013. [Workloads and reproduction](README.md) · [Timing samples](results/timings.tsv)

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
