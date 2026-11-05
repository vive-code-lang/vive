# Checked vector compaction timings

At 65,536 words, removing a quarter or half of the elements and finishing took 1.276× and 1.220× the previous Vive time, and 1.269× and 1.205× Rust’s time. Skipping removal or removing every element took 0.998× and 0.995× the previous Vive time. For separately allocated two-word owners, removing a quarter or half took 1.013× and 1.038× previous and 0.975× and 0.987× Rust. The half-removal owner regression against previous had an IQR of 1.005–1.066. The timed operation includes allocation, initialization, removal, finish, drain and release. [Workloads](README.md)

Adjacent deduplication usually closes an exhausted cursor. At 65,536 words, distinct, grouped and alternating inputs took 1.108–1.164× previous, while all-equal input took 0.827× previous. Across the four owner distributions, deduplication took 0.995–1.020× previous. Its order-sensitive digest and per-payload allocation counts matched in every arm. These full-lifecycle measurements do not isolate the cost of the close instruction.

The client revision is `64a3b7d`, with the source migration from `5b452f9`. The previous compiler and library are `227911e`. All three versioned implementations and both Vive compilers used the same host and target. The matrix contains 3,072 timings, 128 separate allocator audits and 4,033 recorded child launches. Each cell gives the median within-block elapsed-time ratio and inclusive quartiles. [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/compact-finish/results/timings.tsv) · [Allocation counts](results/allocations.tsv) · [Build and run environment](results/environment.json) · [Child processes](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/compact-finish/results/dispatch.jsonl.gz)

| Client | Elements | Prefix removed or distribution | Vive/previous | Vive/Rust | Vive/C++ |
|---|---:|---|---|---|---|
| dedup_owners | 4,096 | distinct | 1.025 [1.012, 1.040] | 0.922 [0.893, 0.942] | 0.855 [0.848, 0.875] |
| dedup_owners | 4,096 | runs of eight | 1.013 [0.998, 1.029] | 0.870 [0.811, 0.897] | 0.821 [0.804, 0.838] |
| dedup_owners | 4,096 | equal | 1.013 [0.987, 1.026] | 0.902 [0.885, 0.918] | 0.817 [0.805, 0.832] |
| dedup_owners | 4,096 | alternating | 1.041 [1.021, 1.051] | 0.944 [0.931, 0.959] | 0.864 [0.849, 0.882] |
| dedup_owners | 65,536 | distinct | 1.020 [1.006, 1.056] | 0.940 [0.911, 0.961] | 0.868 [0.843, 0.897] |
| dedup_owners | 65,536 | runs of eight | 0.995 [0.977, 1.030] | 0.905 [0.870, 0.933] | 0.841 [0.828, 0.861] |
| dedup_owners | 65,536 | equal | 1.003 [0.964, 1.028] | 0.933 [0.903, 0.956] | 0.827 [0.801, 0.850] |
| dedup_owners | 65,536 | alternating | 1.001 [0.974, 1.036] | 0.937 [0.908, 0.963] | 0.850 [0.816, 0.875] |
| dedup_words | 4,096 | distinct | 1.191 [1.180, 1.219] | 1.308 [1.248, 1.351] | 1.008 [0.998, 1.045] |
| dedup_words | 4,096 | runs of eight | 1.135 [1.108, 1.157] | 1.462 [1.288, 1.532] | 1.050 [1.027, 1.069] |
| dedup_words | 4,096 | equal | 0.917 [0.852, 0.928] | 1.261 [1.133, 1.309] | 1.028 [0.985, 1.047] |
| dedup_words | 4,096 | alternating | 1.199 [1.178, 1.216] | 1.303 [1.221, 1.335] | 1.008 [0.996, 1.029] |
| dedup_words | 65,536 | distinct | 1.148 [1.139, 1.165] | 1.291 [1.250, 1.303] | 0.920 [0.914, 0.945] |
| dedup_words | 65,536 | runs of eight | 1.108 [1.093, 1.126] | 1.446 [1.401, 1.479] | 0.913 [0.887, 0.930] |
| dedup_words | 65,536 | equal | 0.827 [0.822, 0.850] | 1.017 [0.997, 1.039] | 0.881 [0.875, 0.912] |
| dedup_words | 65,536 | alternating | 1.164 [1.143, 1.183] | 1.312 [1.287, 1.335] | 0.927 [0.908, 0.938] |
| finish_owners | 4,096 | zero | 1.040 [1.003, 1.057] | 0.971 [0.953, 0.988] | 0.893 [0.864, 0.902] |
| finish_owners | 4,096 | one quarter | 1.040 [1.017, 1.063] | 0.974 [0.955, 0.995] | 0.921 [0.904, 0.939] |
| finish_owners | 4,096 | one half | 1.017 [0.995, 1.042] | 0.963 [0.941, 0.990] | 0.907 [0.886, 0.930] |
| finish_owners | 4,096 | all | 1.007 [0.961, 1.028] | 0.953 [0.929, 0.971] | 0.889 [0.857, 0.902] |
| finish_owners | 65,536 | zero | 1.023 [0.993, 1.053] | 0.986 [0.951, 1.021] | 0.891 [0.864, 0.937] |
| finish_owners | 65,536 | one quarter | 1.013 [0.998, 1.028] | 0.975 [0.959, 0.993] | 0.900 [0.881, 0.925] |
| finish_owners | 65,536 | one half | 1.038 [1.005, 1.066] | 0.987 [0.963, 1.006] | 0.910 [0.900, 0.928] |
| finish_owners | 65,536 | all | 1.014 [0.996, 1.040] | 0.974 [0.944, 0.995] | 0.905 [0.869, 0.922] |
| finish_words | 4,096 | zero | 0.997 [0.990, 1.004] | 0.929 [0.908, 0.980] | 1.043 [1.028, 1.057] |
| finish_words | 4,096 | one quarter | 1.358 [1.264, 1.381] | 1.229 [1.190, 1.315] | 1.415 [1.346, 1.445] |
| finish_words | 4,096 | one half | 1.258 [1.199, 1.284] | 1.172 [1.069, 1.196] | 1.307 [1.251, 1.351] |
| finish_words | 4,096 | all | 1.000 [0.974, 1.045] | 0.873 [0.815, 0.974] | 1.119 [1.095, 1.160] |
| finish_words | 65,536 | zero | 0.998 [0.988, 1.005] | 0.991 [0.967, 1.001] | 0.932 [0.910, 0.944] |
| finish_words | 65,536 | one quarter | 1.276 [1.225, 1.295] | 1.269 [1.247, 1.284] | 1.181 [1.154, 1.192] |
| finish_words | 65,536 | one half | 1.220 [1.205, 1.230] | 1.205 [1.173, 1.222] | 1.114 [1.098, 1.123] |
| finish_words | 65,536 | all | 0.995 [0.979, 1.036] | 0.977 [0.947, 1.000] | 0.893 [0.879, 0.906] |
