# Search and heap measurements

## Dense heap and stable sorting

Release `932d2f4` uses a dense vector for the heap and adds stable sorting by a key independent of the payload. Both borrow resident keys. The inputs, controls, CPU and timing protocol match the earlier releases. Each row gives the median paired time ratio and its interquartile range. The search control again measured 0.982–1.118 times Rust across the four cases. [864 individual samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/algorithms/results/932d2f4/timings.tsv) · [36 allocation audits](results/932d2f4/allocations.tsv) · [Exact build environment](results/932d2f4/environment.json)

| Workload | Size | Vive / Rust [IQR] | Vive / C++ [IQR] |
|---|---:|---:|---:|
| Heap, grow | 4,096 | 1.189 [1.145, 1.207] | 0.918 [0.909, 0.933] |
| Heap, reserve | 4,096 | 1.169 [1.154, 1.215] | 0.926 [0.904, 0.942] |
| Heap, grow | 65,536 | 1.144 [1.127, 1.160] | 1.213 [1.180, 1.250] |
| Heap, reserve | 65,536 | 1.124 [1.100, 1.142] | 1.201 [1.155, 1.230] |
| Stable sort, mixed ranks | 4,096 | 1.277 [1.263, 1.307] | 0.948 [0.931, 0.961] |
| Stable sort, sorted ranks | 4,096 | 0.953 [0.942, 0.970] | 0.574 [0.568, 0.596] |
| Stable sort, mixed ranks | 65,536 | 1.580 [1.520, 1.642] | 1.123 [1.113, 1.161] |
| Stable sort, sorted ranks | 65,536 | 0.989 [0.964, 1.018] | 0.513 [0.505, 0.531] |

The stable workloads allocate one two-word payload per input record in each language. The sorted Vive path scans once without scratch storage. The mixed path merges index arrays and then permutes the original entries. Its largest measured gap was 58% against Rust at 65,536 records. The targeted ownership suite separately checked every payload in 296 traces and denied both scratch allocations before the permutation began. [Ownership and refusal runner](check_stable.py)

## Checked conditional selection in search

At `28faa9d` search halves the remaining interval at each iteration and selects its next base with a checked word comparison. Clang 18 emits a conditional move for that decision. The bounds checks remain in the emitted machine code. The compiler and runtime came from an isolated build of the exact published revision. The same workloads, controls, CPU, interleaving, digest oracle and allocation checks were used for both releases. [Individual samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/algorithms/results/28faa9d/timings.tsv) · [Allocation counts](results/28faa9d/allocations.tsv) · [Build environment](results/28faa9d/environment.json)

| Search workload | Size | Vive / Rust [IQR] | Vive / C++ [IQR] |
|---|---:|---:|---:|
| Ordered | 4,096 | 1.005 [0.981, 1.031] | 0.768 [0.754, 0.787] |
| Mixed | 4,096 | 1.115 [1.085, 1.145] | 0.785 [0.781, 0.806] |
| Ordered | 65,536 | 0.976 [0.960, 1.017] | 0.768 [0.747, 0.807] |
| Mixed | 65,536 | 1.027 [0.997, 1.073] | 0.788 [0.755, 0.801] |

The 4,096-element mixed trace remains 11.5% slower than Rust by the paired median. The unchanged heap measured 1.559/1.497 times Rust at 4,096 (grow/reserve) and 1.172/1.153 at 65,536. Each release has its own 24 paired blocks; an interquartile range describes sample spread. These measurements cover successful operations on this host.

## First library release

The first release used library commit `4060a81` and the checked compiler built at `cefed2b`. The runtime headers in the build and release tree matched. Each cell gives the median of 24 within-block elapsed-time ratios, followed by the middle half of those ratios. A ratio above one means Vive took longer. Timings include allocation, construction, all queries or removals, and destruction on an Intel Xeon Platinum 8573C. [Workloads and reproduction](README.md) · [576 individual samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/algorithms/results/4060a81/timings.tsv) · [Build environment](results/4060a81/environment.json)

| Workload | Size | Vive / Rust | Vive / C++ |
|---|---:|---:|---:|
| Search, ordered | 4,096 | 3.305 [3.245, 3.376] | 2.505 [2.452, 2.543] |
| Search, mixed | 4,096 | 6.079 [5.896, 6.227] | 4.190 [4.006, 4.288] |
| Search, ordered | 65,536 | 2.463 [2.425, 2.572] | 1.915 [1.810, 1.967] |
| Search, mixed | 65,536 | 3.661 [3.484, 3.833] | 2.728 [2.602, 2.794] |
| Heap, grow | 4,096 | 1.544 [1.512, 1.582] | 1.139 [1.097, 1.159] |
| Heap, reserve | 4,096 | 1.496 [1.466, 1.524] | 1.136 [1.084, 1.174] |
| Heap, grow | 65,536 | 1.174 [1.152, 1.198] | 1.208 [1.184, 1.225] |
| Heap, reserve | 65,536 | 1.168 [1.131, 1.216] | 1.212 [1.176, 1.251] |

All three implementations returned the expected digest. Each heap allocated 6,144 or 98,304 two-word blocks at the respective sizes. All measured allocations had matching frees. [Allocation counts and digests](results/4060a81/allocations.tsv)
