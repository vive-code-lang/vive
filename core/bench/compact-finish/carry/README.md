# Carrying the unread suffix after a refused close

At 65,536 words, removing a quarter or half of the vector took 1.136× and 1.078× Rust’s time. The corresponding first checked version took 1.269× and 1.205× Rust in a separate cohort. In a direct source-only comparison, continuing to the next unread element after each keep took 0.882 [0.864, 0.904]× and 0.902 [0.885, 0.915]× the time of checking close again. No-removal and all-removed word medians were both 0.999× in that comparison. [First checked cohort](../RESULTS.md)

For two-word owners, the partial cases took 0.972× and 0.965× Rust’s time and 1.013× and 1.012× the previous native finish. Adjacent word deduplication on distinct keys, runs of eight and alternating keys still took 1.291×, 1.415× and 1.298× Rust’s time. All-equal words took 1.006 [0.999, 1.021]× Rust’s time. Closing an exhausted cursor directly in the source-only experiment failed to recover those three gaps and slowed all-equal word deduplication.

The release matrix uses `ee5b2b1` and the earlier native finish at `227911e`. The 32 cells cover 3,072 full-lifecycle timings, 128 allocation audits and 4,033 recorded successful child launches. All cells contain the 24 possible four-arm orders. The table reports median paired elapsed time with inclusive quartiles. [Timings](timings.tsv) · [Allocator counts](allocations.tsv) · [Environment](environment.json) · [Child processes](dispatch.jsonl.gz)

| Client | Elements | Prefix removed or distribution | Vive/previous | Vive/Rust | Vive/C++ |
|---|---:|---|---|---|---|
| dedup_owners | 4,096 | distinct | 1.006 [0.977, 1.018] | 0.908 [0.893, 0.919] | 0.849 [0.829, 0.859] |
| dedup_owners | 4,096 | runs of eight | 1.025 [1.008, 1.050] | 0.857 [0.802, 0.924] | 0.843 [0.829, 0.858] |
| dedup_owners | 4,096 | equal | 1.005 [0.993, 1.031] | 0.911 [0.890, 0.935] | 0.829 [0.813, 0.849] |
| dedup_owners | 4,096 | alternating | 1.004 [0.986, 1.020] | 0.918 [0.906, 0.927] | 0.841 [0.828, 0.865] |
| dedup_owners | 65,536 | distinct | 1.007 [0.993, 1.024] | 0.924 [0.918, 0.933] | 0.852 [0.839, 0.866] |
| dedup_owners | 65,536 | runs of eight | 1.004 [0.983, 1.025] | 0.914 [0.882, 0.928] | 0.842 [0.816, 0.864] |
| dedup_owners | 65,536 | equal | 1.015 [1.003, 1.025] | 0.940 [0.929, 0.964] | 0.839 [0.829, 0.854] |
| dedup_owners | 65,536 | alternating | 1.010 [0.987, 1.022] | 0.921 [0.910, 0.933] | 0.844 [0.830, 0.854] |
| dedup_words | 4,096 | distinct | 1.174 [1.162, 1.210] | 1.228 [1.185, 1.282] | 0.997 [0.983, 1.031] |
| dedup_words | 4,096 | runs of eight | 1.142 [1.118, 1.168] | 1.423 [1.328, 1.491] | 1.035 [1.018, 1.055] |
| dedup_words | 4,096 | equal | 0.915 [0.895, 0.932] | 1.152 [1.093, 1.269] | 1.004 [0.969, 1.030] |
| dedup_words | 4,096 | alternating | 1.204 [1.183, 1.213] | 1.278 [1.226, 1.363] | 1.019 [0.999, 1.043] |
| dedup_words | 65,536 | distinct | 1.149 [1.132, 1.180] | 1.291 [1.273, 1.325] | 0.917 [0.906, 0.939] |
| dedup_words | 65,536 | runs of eight | 1.099 [1.070, 1.108] | 1.415 [1.406, 1.435] | 0.913 [0.892, 0.928] |
| dedup_words | 65,536 | equal | 0.823 [0.813, 0.832] | 1.006 [0.999, 1.021] | 0.881 [0.870, 0.889] |
| dedup_words | 65,536 | alternating | 1.163 [1.134, 1.176] | 1.298 [1.267, 1.314] | 0.930 [0.914, 0.946] |
| finish_owners | 4,096 | zero | 1.026 [1.019, 1.043] | 0.967 [0.937, 0.980] | 0.886 [0.865, 0.903] |
| finish_owners | 4,096 | one quarter | 1.017 [1.005, 1.031] | 0.953 [0.936, 0.976] | 0.897 [0.882, 0.913] |
| finish_owners | 4,096 | one half | 1.019 [0.978, 1.029] | 0.951 [0.927, 0.970] | 0.899 [0.887, 0.907] |
| finish_owners | 4,096 | all | 1.028 [1.003, 1.043] | 0.946 [0.922, 0.960] | 0.881 [0.868, 0.895] |
| finish_owners | 65,536 | zero | 1.025 [1.012, 1.033] | 0.972 [0.955, 0.985] | 0.883 [0.865, 0.900] |
| finish_owners | 65,536 | one quarter | 1.013 [1.000, 1.025] | 0.972 [0.964, 0.978] | 0.903 [0.892, 0.912] |
| finish_owners | 65,536 | one half | 1.012 [0.995, 1.021] | 0.965 [0.946, 0.977] | 0.897 [0.888, 0.908] |
| finish_owners | 65,536 | all | 1.012 [1.005, 1.030] | 0.981 [0.960, 0.991] | 0.893 [0.884, 0.906] |
| finish_words | 4,096 | zero | 1.004 [0.991, 1.015] | 0.939 [0.902, 0.980] | 1.037 [1.009, 1.052] |
| finish_words | 4,096 | one quarter | 1.164 [1.120, 1.215] | 1.108 [1.078, 1.158] | 1.234 [1.194, 1.281] |
| finish_words | 4,096 | one half | 1.130 [1.075, 1.178] | 1.049 [1.013, 1.119] | 1.159 [1.143, 1.191] |
| finish_words | 4,096 | all | 1.013 [0.990, 1.025] | 0.876 [0.788, 0.948] | 1.114 [1.030, 1.151] |
| finish_words | 65,536 | zero | 0.996 [0.980, 1.004] | 0.994 [0.982, 1.003] | 0.931 [0.926, 0.936] |
| finish_words | 65,536 | one quarter | 1.133 [1.107, 1.167] | 1.136 [1.121, 1.157] | 1.057 [1.039, 1.077] |
| finish_words | 65,536 | one half | 1.099 [1.082, 1.137] | 1.078 [1.061, 1.108] | 0.999 [0.989, 1.037] |
| finish_words | 65,536 | all | 0.998 [0.981, 1.006] | 0.982 [0.968, 0.993] | 0.877 [0.870, 0.887] |
