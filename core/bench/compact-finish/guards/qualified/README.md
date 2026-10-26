# Proved immediate cursor keep

At 65,536 words, compaction after removing a quarter or half of the prefix took 0.770× and 0.783× the checked parent's time. The same workloads took 1.007 [0.988, 1.019]× and 0.996 [0.983, 1.016]× Rust. Both intervals include one. The no-removal and all-removed cases took 1.000× and 0.990× the parent. Owning compaction ranged from 0.964× to 0.992× Rust, including construction and destruction.

The candidate is the isolated commit `0acaa69691ad0d87b7243ec772cbeba564694f53` on `ee5b2b1a9c570d6852701b784cd6e3d5486bbaf4`. Its Lean certificate analyzes incoming checked control-flow edges to a cursor keep. An immediate successful next with the same cursor establishes a vacancy. A self-retry can also rely on the established fact. At admitted sites, the native compiler emits the original typed transfer without the redundant test. Other joins retain the checked transfer. Applying the two-file patch to that parent reproduces the candidate. [Compiler and proof patch](source/immediate.patch)

| 65,536-word dedup distribution | Candidate / parent | Candidate / Rust |
|---|---:|---:|
| Distinct | 0.807 | 1.236 |
| Runs of eight | 0.533 | 1.210 |
| All equal | 0.731 | 1.059 |
| Alternating | 0.775 | 1.207 |

All four actual C exports match the corresponding manually edited `immediate` units in the earlier screen. Dedup exhausts its cursor before finish. Its speed change includes the consequences of compiling that enclosing client, even where the admitted keep never executes. The long-run ratios differ from the four-lifecycle screen, including all-equal dedup. Two-word owner dedup ranged from 0.907× to 0.941× Rust. [Earlier screen](../README.md) · [All paired quartiles](qualified-ratios.tsv)

The independent holdout exercises a joined keep supplied externally, a previously consumed vacancy, and immediate sites. Its five original emitted guards become two. Both unproved guards remain. The candidate passed 3,936 holdout histories and 51 reference cases, 6,160 compaction histories with 40 reference cases, eight faults and eight checker rejections, and 6,632 dedup traces with 118 reference cases under Clang and GCC ASan/UBSan. The holdout sources reproduce from `core/bench/cursor-fact/` on the parent plus patch. [Holdout source](source/holdout.vive) · [Emitted C](source/held-out.c) · [Suite output](checks/)

All four arms passed 512 independent digest checks and 128 exact six-component allocation comparisons. Timing reused the unchanged parent, Rust and C++ products from the carry release. All 32 cells include every four-arm order, with a common repetition count per cell. The 3,072 intervals lasted 136.45–1,061.38 ms. No rows were excluded. CPU 30 was pinned and its sibling kept clear. Other host work used separate cores. The result qualifies this isolated compiler and these clients. [Timing samples](qualified-timings.tsv) · [Repetitions](qualified-reps.json) · [All 3,328 launches](qualified-dispatch.jsonl.gz) · [Build and allocator output](release-build.jsonl.gz) · [Parent release](../../carry/README.md)
