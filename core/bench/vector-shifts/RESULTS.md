# Indexed vector performance

At `f40b2dd` the four ordered remove-and-insert workloads took 0.97–0.99× Rust's time. Swap removal and push took 0.96–0.98× Rust's time. These are complete lifecycles on two-owner records. Constructing and draining them is included in every arm. Each lifecycle performs at most 64 edits regardless of vector size. [Control sources and oracle](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-shifts/results/timings.tsv)

Each cell contains 24 paired blocks on one Xeon 8573C core. All six method orders occur four times. Every sample runs four complete lifecycles. The ratios below are within-block medians with inclusive interquartile ranges. All 24 allocation audits matched the independent expected result and observed one backing allocation plus two allocations per record. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

| Edit | Entries | Positions | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Remove and insert | 4,096 | Front | 0.991 [0.967–1.010] | 0.710 [0.707–0.723] |
| Remove and insert | 4,096 | Permuted | 0.975 [0.958–0.986] | 0.582 [0.574–0.590] |
| Remove and insert | 65,536 | Front | 0.972 [0.935–1.008] | 0.787 [0.760–0.802] |
| Remove and insert | 65,536 | Permuted | 0.965 [0.947–0.998] | 0.684 [0.663–0.690] |
| Swap remove and push | 4,096 | Front | 0.984 [0.973–0.992] | 0.995 [0.967–1.013] |
| Swap remove and push | 4,096 | Permuted | 0.961 [0.936–0.970] | 0.953 [0.943–0.971] |
| Swap remove and push | 65,536 | Front | 0.969 [0.925–0.990] | 0.975 [0.955–1.019] |
| Swap remove and push | 65,536 | Permuted | 0.963 [0.922–0.989] | 0.970 [0.935–0.994] |
