# Core compile time with shared SSA bindings and control flow

On an Apple M5 Max, compiling the PNG row from source to C took 4.7% and 4.6% less time on two seeds. Warm admission of all 21 PNG procedures took 27% less time on both seeds. It still took 0.70–0.73 ms more than the pre-SSA compiler. The isolated SHA-256 construction and word pass took 65% and 66% less time. All measured C and Rust outputs matched the scalar SSA release. [Baseline](https://github.com/vive-code-lang/vive/commit/3b6153186531ce728dd6d30f98634c0b7e666ba6) · [Candidate](https://github.com/vive-code-lang/vive/commit/4c581374737dd17629de99ebca02b7e779fdaf0d)

A three-second native sample of the SHA-256 construction and word pass placed 735 of 2,495 main-thread samples inside array copying under predecessor lookup. A second three-second sample on the candidate found two of 2,480 main-thread samples inside array copying during SSA name lookup. The builder now updates its name table in place, stores the sparse bindings at each instruction and indexes each straight-line write once by slot and source instruction. The checked graph computes reachability and direct calls once on demand. This replaces the separate discovery cache for batch exports. Production Lean under `core/Vive` has 169 added and 195 removed lines, a net reduction of 26. [SSA construction](../../../core/Vive/Core/SSA/Build.lean) · [Procedure control flow](../../../core/Vive/Core/IR/ControlFlow.lean)

## Complete Vive compilation

The focused PNG measurement runs `nativeC export ports/ffmpeg/png_encode.vive png_encode_row vive_probe` as a fresh process. Its wall clock starts before process launch and ends after C emission. Each seed contains 128 balanced before/after pairs, following one warm-up pair. The median ratio and its 95% interval use within-pair observations. [Raw complete-export clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/png-complete.json.gz)

| Seed | Baseline median | Candidate median | Paired change and 95% interval |
| --- | ---: | ---: | ---: |
| 20261102 | 16.67 ms | 15.86 ms | -4.7% [-5.7%, -3.6%] |
| 7112026 | 16.85 ms | 16.04 ms | -4.6% [-6.0%, -3.0%] |

## PNG compiler stages

The native in-process observer runs the same source loader, declaration builder, checker and C exporter. Each observation performs 16 exports. Each seed balances all six orders of the three compilers across 36 trials. Each cell gives median time per export for pre-SSA `b23d8d2d2`, scalar SSA `3b6153186` and this revision, in that order. The entry reaches 10 of the 21 admitted procedures. [Stage observer](../2026-11-03-checked-ssa/ExportClock.lean) · [Raw stage clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/png-stages.json.gz)

| Stage | Seed 20261102 | Seed 7112026 |
| --- | ---: | ---: |
| Load source | 308 → 308 → 309 µs | 314 → 333 → 325 µs |
| Build declarations | 537 → 552 → 553 µs | 546 → 565 → 558 µs |
| Check the graph | 935 → 2,236 → 1,633 µs | 944 → 2,285 → 1,678 µs |
| Optimize and render C | 1,487 → 1,686 → 1,632 µs | 1,467 → 1,750 → 1,691 µs |

Replaying SSA construction on each admitted procedure’s coalesced frame separates construction from the other checks in admission. The five largest absolute savings are shown below. Each observation repeats construction 128 times, with 32 balanced pairs per seed. [All procedure clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/png-procedures.json.gz)

| Procedure | Instructions | Baseline → candidate, seed 20261102 | Baseline → candidate, seed 7112026 |
| --- | ---: | ---: | ---: |
| `png_encode_prefix` | 57 | 200.6 → 86.8 µs | 196.0 → 85.0 µs |
| `png_encode_row` | 36 | 151.9 → 60.9 µs | 147.6 → 59.2 µs |
| `png_encode_filter` | 39 | 97.7 → 47.1 µs | 95.0 → 45.6 µs |
| `png_file_pixel` | 45 | 97.1 → 48.1 µs | 95.6 → 47.0 µs |
| `png_encode_gather` | 40 | 105.6 → 59.6 µs | 103.8 → 57.9 µs |

## Other compile-time workloads

Each cell gives the isolated SSA construction and word-optimization medians, followed by the paired change in complete C export and its 95% interval. Each seed contains 32 balanced pairs. The isolated clock performs 512 iterations per observation. [Study and commands](../../studies/core/range_planning/README.md) · [Seed 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/clock-20261102.json.gz) · [Seed 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/clock-7112026.json.gz)

| Workload | Seed 20261102 | Seed 7112026 |
| --- | --- | --- |
| record-field | 23.8 → 18.5 µs<br>-2.1% [-7.9%, +2.2%] | 23.8 → 18.4 µs<br>+0.3% [-5.1%, +3.5%] |
| png-copy | 22.4 → 19.8 µs<br>-6.2% [-8.4%, -2.0%] | 26.0 → 22.3 µs<br>-3.9% [-7.4%, +0.0%] |
| record-copy-join | 29.9 → 24.9 µs<br>-1.0% [-6.2%, +8.6%] | 31.3 → 26.0 µs<br>-3.1% [-5.8%, +3.8%] |
| selected-copies | 27.4 → 23.5 µs<br>+0.7% [-3.3%, +4.0%] | 31.0 → 26.3 µs<br>-3.7% [-6.7%, +4.5%] |
| av1-header | 27.9 → 25.8 µs<br>-3.1% [-6.3%, -0.5%] | 29.2 → 27.0 µs<br>-1.0% [-2.9%, +1.8%] |
| copied-call | 12.5 → 11.7 µs<br>+0.4% [-3.0%, +2.4%] | 12.7 → 11.5 µs<br>-0.5% [-3.8%, +4.5%] |
| loop-snapshot | 19.4 → 16.4 µs<br>-1.4% [-4.6%, +1.5%] | 22.9 → 19.3 µs<br>-2.6% [-5.9%, -0.4%] |
| limited-loop | 44.1 → 37.6 µs<br>+0.2% [-10.9%, +6.0%] | 46.7 → 39.0 µs<br>-3.3% [-5.5%, +4.7%] |
| sha256-compress | 468.4 → 165.9 µs<br>-3.3% [-5.5%, -1.3%] | 411.7 → 140.2 µs<br>-0.9% [-7.6%, +1.4%] |

## Construction with a wide frame

The scaling probe initializes each word local, updates every local four times in one basic block and returns. It times construction of the SSA graph. Each width uses 16 balanced pairs. An intermediate builder kept a persistent map of preceding writes at every instruction. At 2,048 locals the baseline and intermediate medians were 10.66 and 11.75 ms. The paired change was +2.7% with a 95% interval of −5.3% to +15.3%, leaving the direction uncertain. The final builder keeps one ordered array of writes per scalar home and searches within the current block. [Native probe](../../studies/core/range_planning/WideClock.lean) · [Intermediate scaling clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/prefix-map-wide.json.gz) · [Final scaling clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/wide.json.gz)

| Word locals | Instructions | Baseline | Candidate | Paired change and 95% interval |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 81 | 51.0 µs | 44.1 µs | -13.2% [-15.5%, -11.1%] |
| 128 | 641 | 502.2 µs | 410.3 µs | -17.4% [-21.5%, -13.7%] |
| 512 | 2,561 | 1,874.9 µs | 1,506.0 µs | -18.9% [-24.6%, -13.1%] |
| 2,048 | 10,241 | 8,237.5 µs | 6,450.6 µs | -21.4% [-25.5%, -19.2%] |

## Generated code and native execution

- Both compilers processed the same 1,447 source inputs. In 1,290 admitted graphs, all 9,027 successful C exports and 5,052 successful Rust exports matched byte for byte. C headers, provider declarations, generated Rust bindings and diagnostics also matched. An imported procedure can be exported in more than one linked graph. [Per-input output inventory](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-core-compile-time/output-parity.tsv.gz)
- The gap observer reproduced all 17,388 prior decisions, including 3,275 proved accesses. All 32 native workload shapes passed against both Vive compilers, Clang C++ and Rust. The generated C files and Clang objects matched for all 27 kernels on the M5. The baseline and candidate also produced identical source and rustc objects for three safe Rust exports on the M5. [Access ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-checked-ssa/access-sites.tsv.gz)
- All 391 Surface cases passed through admission, reference execution and native C at `-O0` and `-O2`. The checked optimizer integration matched 4,727 reference frames, 14,181 C frames with canary checks and 795 safe Rust reads. Linux x86-64 also matched generated C and Clang objects for PNG, SHA-256, the copied-record join and the bounded loop. C and Rust batch exports matched on Linux, and 26 Surface exports passed 393 reference and 393 Rust calls. Linux ASan/UBSan used GCC 13.3.
- Clang compilation and native execution were checked separately from the Vive compile-time clocks. The native measurements here concern correctness and object identity. Execution latency was unmeasured.
