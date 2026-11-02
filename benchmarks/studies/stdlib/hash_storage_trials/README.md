# Xatu hash-table treatment clocks

These seven selectors reissue the checked, Rust and C++ programs used in the Xatu hash-table studies. Each selector can run its historical grader over the original records, run a short source-built comparison, or select the original full schedule.

```sh
./benchmarks/bench study stdlib-hash-clear-sparse-bulk --history
./benchmarks/bench study stdlib-hash-clear-sparse-bulk
./benchmarks/bench study stdlib-hash-clear-sparse-bulk --full --cpu 44
```

The original records contain 9,608 children across seven experiments. The owning-key operation study measures the complete operation. The other six record an inner interval and an enclosing lifetime for each child. The independent baseline used its own checked and Rust executables and 1,812 children. [Baseline receiver](../hash_storage_joined/README.md)

| Selector | Historical comparison | Cells | Admitted / attempted groups | Children |
|---|---|---:|---:|---:|
| `stdlib-hash-clear-sparse-bulk` | Ordinary `e4de8ce7`, sparse clear `0be11667`, Rust | 64 | 384 / 511 | 1,917 |
| `stdlib-hash-clear-occupied-search` | W33 ordinary `82462b6e`, occupied-slot search `786695ae`, Rust | 64 | 384 / 568 | 2,088 |
| `stdlib-hash-set-bitmap-clear` | Directory `cd412584`, validity bitmap `7bf9fdc5`, Rust | 64 | 384 / 599 | 2,181 |
| `stdlib-hash-clear-word-three-arm` | Mapped public word programs, Rust, C++ unordered collections | 8 | 48 / 62 | 234 |
| `stdlib-hash-clear-word-four-arm` | W33 ordinary and occupied-search word programs, Rust, the same C++ control | 8 | 64 / 102 | 472 |
| `stdlib-hash-set-directory-operations` | Ordinary, bitmap, inverted bitmap, Rust on owning-key operations | 16 | 128 / 264 | 1,184 |
| `stdlib-hash-set-directory-phases` | The three directory layouts and Rust on word insertion and lookup phases | 20 | 160 / 343 | 1,532 |

## What changed in the historical programs

The first sparse-clear implementation could clear occupancy bytes in bulk when the value required no disposal. It walked occupied storage and disposed of owning values. Across the 32 workload groups, eight met the historical improvement rule inside clear and four met the slowdown rule. Six improved over the full lifetime and three slowed down. The W33 occupied-search version skipped empty runs while locating owning values. Its corresponding result was eight clear improvements and six lifetime improvements, with no group meeting the slowdown rule.

The first directory bitmap reduced the work required to clear bucket heads. Seven groups improved inside clear. Across complete lifetimes, one improved and three slowed down. The inverted directory representation then received two separate studies. All eight owning-key operation groups stayed below the original decision threshold. For word keys, the inverted representation crossed the slowdown threshold in eight of ten marked phase groups and nine of ten lifetime groups. The phases cover fresh insertion, successful lookup, mixed hit/miss lookup, duplicate insertion and refill. Clear precedes the refill phase marker.

The C++ studies use the actual `std::unordered_map<uint64_t, uint64_t>` and `std::unordered_set<uint64_t>` code at `bca71987`. The three-role study used the mapped word programs retained for the public `6acf3f97` benchmark. The recorded resize comparison identifies the word products at `d4896164`. The four-role study instead used the original W33 `82462b6e` and `786695ae` checked programs. [Mapped product comparison](https://github.com/vive-code-lang/vive/blob/d48961646cddd0f1c23cd93ad94c12f8bb1e69f2/core/bench/hash-storage/region/results/receiver-3a99.json) · [Original C++ collection bodies](https://github.com/vive-code-lang/vive/blob/bca71987d26cd3cdff4a75a57662aa9ef5aae4b8/core/bench/hash-storage/region/clock.cpp)

## Reproducing a study

Use x86-64 Linux, Lean 4.19.0, Clang/Clang++ 18 and Rust 1.88.0. `--cache DIR` shares prepared sources, issuers and executables across the seven selectors. `--stage-only` recovers the public inputs. `--build-only` builds the roles. `--out DIR` saves the raw process rows, admission groups, paired ratios and physical PID marker files.

The bounded comparisons use a 30 ms per-arm calibration target and selected cases in both link orders. `--all-cells` uses that target across every original cell. `--full` restores the complete original case list and 175 ms target. All use the original seed and arm order. Three-role runs retain six permutations per cell. Four-role runs retain eight balanced groups per cell. The old C++ studies use CPUs 32/33 and 72/73 respectively. The other five historical schedules use 44/45. The qualified fresh windows use 72/73 on the Xeon Platinum 8573C.

The public source stager reads five reachable carrier revisions and applies retained Git changes to the selected compiler, library and operator files. Its source markers distinguish the public base from the measured historical revision. Nine library/compiler revisions have four distinct sets of compiler inputs. The restored sources passed 1,792 file comparisons against the historical Git objects using a separate public-only store. [Compiler inputs](recovery/core.json.gz) · [Operator inputs](recovery/operators.json.gz)

For the owning-key operation, the original producer emits the checked and Rust worker objects, the caller object, and the clock-first executable. The transient script for the eight kernel-first links was absent from the inventoried workdir payloads. This receiver links the same emitted worker before the caller, using the recorded entry symbol. The historical reducer preserves its original process rows, link labels, allocation census and selection decisions.

The saved records preserve every historical PID, full stdout witness, per-arm repetition count and admission group. The original graders reproduce the retained numeric tables. The word C++ graders also reproduce their independent eight-cell summaries. [Original records](history/) · [Fresh qualification](qualification.json) · [Fresh process and marker records](samples.json.gz)

## Fresh measurements

The seven short defaults measured 1,026 children in 32 cells and admitted 220 of 231 groups. The separate 30 ms series covered all 244 original cells. It measured 7,204 children, admitted 1,552 of 1,764 groups, and recorded 86,264,038 marked intervals. The three-role word comparison also completed its original eight-cell, 175 ms schedule with 195 children and 48 of 49 groups admitted. In 64 sparse-clear and W33 executables, both linked marker-call instructions, the marker address and its applicable GOT relocations match the archived observations.

In the short kernel-first window for a full 65,536-entry word map, sparse bulk reduced clear from 324.363 to 1.842 µs. Rust took 2.092 µs. The enclosing lifetimes were 1.015, 0.667 and 0.994 ms. For a full word set, the directory bitmap reduced clear from 20.299 to 1.093 µs while the enclosing lifetime rose from 0.613 to 0.639 ms. In the separately marked fresh-insertion phase, the ordinary directory took 715.451 µs and the inverted directory took 797.947 µs. Their enclosing lifetimes were 0.748 and 0.832 ms.

