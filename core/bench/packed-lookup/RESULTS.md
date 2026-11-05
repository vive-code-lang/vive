# Borrowing query bytes

All four arms build, query and destroy a map or set. The copying Vive control uses the same library and temporarily allocates each lookup key. The borrowing Vive, Rust and C++ arms query independent interior byte views directly. The table gives the median within-block elapsed-time ratio and inclusive interquartile range. Lower values favor Vive.

| Table | Size | Key | Hits | Vive/copying | Vive/Rust | Vive/C++ |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Map | 4,096 | Short | 100% | 0.848 [0.833, 0.879] | 1.103 [1.064, 1.166] | 0.846 [0.828, 0.881] |
| Map | 4,096 | Short | 75% | 0.840 [0.804, 0.855] | 1.080 [1.044, 1.097] | 0.833 [0.816, 0.853] |
| Map | 4,096 | Long | 100% | 0.840 [0.822, 0.877] | 1.100 [1.044, 1.124] | 0.830 [0.819, 0.853] |
| Map | 4,096 | Long | 75% | 0.847 [0.835, 0.871] | 1.126 [1.107, 1.146] | 0.850 [0.818, 0.869] |
| Map | 65,536 | Short | 100% | 0.826 [0.793, 0.876] | 1.006 [0.970, 1.068] | 0.738 [0.717, 0.911] |
| Map | 65,536 | Short | 75% | 0.824 [0.799, 0.867] | 1.013 [0.957, 1.061] | 0.709 [0.680, 0.752] |
| Map | 65,536 | Long | 100% | 0.846 [0.812, 0.880] | 1.045 [1.001, 1.082] | 0.780 [0.756, 0.814] |
| Map | 65,536 | Long | 75% | 0.856 [0.832, 0.893] | 1.147 [1.099, 1.222] | 0.754 [0.740, 0.806] |
| Set | 4,096 | Short | 100% | 0.726 [0.713, 0.741] | 0.815 [0.799, 0.874] | 0.586 [0.578, 0.604] |
| Set | 4,096 | Short | 75% | 0.739 [0.716, 0.763] | 0.815 [0.792, 0.831] | 0.580 [0.566, 0.591] |
| Set | 4,096 | Long | 100% | 0.736 [0.716, 0.769] | 0.873 [0.854, 0.890] | 0.608 [0.579, 0.635] |
| Set | 4,096 | Long | 75% | 0.738 [0.730, 0.768] | 0.905 [0.891, 0.946] | 0.597 [0.586, 0.615] |
| Set | 65,536 | Short | 100% | 0.717 [0.697, 0.725] | 0.973 [0.945, 1.028] | 0.638 [0.622, 0.652] |
| Set | 65,536 | Short | 75% | 0.701 [0.683, 0.727] | 0.919 [0.880, 0.954] | 0.601 [0.594, 0.616] |
| Set | 65,536 | Long | 100% | 0.704 [0.683, 0.717] | 0.918 [0.794, 0.979] | 0.646 [0.619, 0.668] |
| Set | 65,536 | Long | 75% | 0.727 [0.697, 0.741] | 1.001 [0.941, 1.049] | 0.647 [0.616, 0.667] |

At 65,536 queries the borrowed path avoids 65,536 temporary allocations for each table and workload. Its map lifecycle takes 0.824–0.856× the copying time and its set takes 0.701–0.727×. The largest Rust gap is the 75%-hit long-key map at 1.147×. The set ranges from 0.918× to 1.001× Rust. These times include input ingestion, table layout, hashing, equality, reading residents, allocation and destruction.

Source `459b7ca`, Intel Xeon Platinum 8573C, CPU 30. In each of 16 workloads all 24 four-arm execution orders appear once. Each observation covers four complete lifecycles. All 384 blocks match the independent Python digest. The 64 separate allocation audits record and balance malloc, calloc, and initial-realloc counts against frees. The Rust and C++ control hash implementations each match 74 independent full-hash cases.

[Timing rows](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/packed-lookup/results/timings.tsv) · [Allocator counters](results/allocations.tsv) · [Environment](results/environment.json) · [Process launch and exit ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/packed-lookup/results/dispatch.jsonl.gz)
