# Compaction keep-guard screen

On 65,536 words, removing the retry guard immediately after a successful cursor read took 0.883× and 0.903× checked time when finishing after a quarter or half of the prefix had been removed. The no-removal and all-removed cases took 1.002× and 0.993×. For two-word owners, the four ratios ranged from 0.989× to 1.001×. [Paired quartiles for all cells](ratios.tsv)

The four arms use the same release at `ee5b2b1`. `vive` is its emitted C. `immediate` omits only the keep guard that retries itself immediately after successful next in finish. `change` omits only the dedup guard on the change-of-run path after comparing two values. `both` applies both edits. Every arm retains the guard on dedup's last keep after exhaustion. These generated-C edits measure a possible compiler transformation. Type-checked admission and negative controls are separate work. [Source variants and build commands](sources/) · [Checked program versus Rust](../carry/README.md)

| 65,536-word dedup distribution | immediate / vive | change / vive | both / vive |
|---|---:|---:|---:|
| Distinct | 0.864 | 0.989 | 0.869 |
| Runs of eight | 0.754 | 0.971 | 0.760 |
| All equal | 1.005 | 1.048 | 1.005 |
| Alternating | 0.859 | 0.999 | 0.854 |

Normal dedup reaches finish after exhausting the cursor. It does not execute the immediate keep in finish. Removing that guard still changed Clang's generated code for the enclosing workload, including the exported word function's size from 1,017 to 1,731 bytes. The dedup timing measures this whole-binary effect. It does not measure a branch saved on each duplicate. Two-word owner dedup under the immediate edit ranged from 0.998× to 1.012× checked time.

Clang 18 release and GCC ASan/UBSan builds passed 896 digest comparisons. All 128 allocation checks reproduced the checked release's six allocator components. The CPU 30 run retained all 24 four-arm orders in each of 32 cells, 3,072 timing rows, and the original outputs for 3,200 child processes including warmups. Samples contain four full lifecycles and span 16.2 µs to 15.86 ms. Of those, 765 lasted less than 100 µs. Each reported ratio is the median of 24 within-block ratios. [Timing samples](timings.tsv) · [Timing dispatch](dispatch.jsonl.gz) · [Build and allocation outputs](sources/build.jsonl.gz)

The saved drivers contain their original host paths. To reproduce them elsewhere, point the release path at a build of `ee5b2b1` and the timing path at the output of the compact-finish harness. Retain the same generated C, headers, clocks and optimization flags. The historical binary names and process arguments remain in the original dispatch.
