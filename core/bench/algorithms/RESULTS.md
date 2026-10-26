# Search and heap measurements

The first release used library commit `4060a81` and the checked compiler built at `cefed2b`. The runtime headers in the build and release tree matched. Each cell gives the median of 24 within-block elapsed-time ratios, followed by the middle half of those ratios. A ratio above one means Vive took longer. Timings include allocation, construction, all queries or removals, and destruction on an Intel Xeon Platinum 8573C. [Workloads and reproduction](README.md) · [576 individual samples](results/4060a81/timings.tsv) · [Build environment](results/4060a81/environment.json)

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
