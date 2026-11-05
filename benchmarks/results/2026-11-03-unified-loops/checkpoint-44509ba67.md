# Unified Core loop optimizer
This checkpoint compares the pre-loop compiler `794e55638` with the first integrated compiler `44509ba67`. The largest native gains were the Xeon PCM copy, checked byte addition on both machines, and a padded RGBA transpose. The earliest possible addition failure and the fused Sobel row cost more at the measured compiler revision. The 128-access compiler stress case became substantially cheaper. Small loops with additional plan alternatives generally took longer to compile.

Both Vive runtime arms compile to C with the same Clang as the handwritten C++ control. The fourth arm is handwritten Rust. Generated safe Rust has its own six-arm byte-sum comparison. Each native seed ran all 39 workload shapes with the same input, checksum, independent correctness checks and balanced arm order. [Native results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/native.tsv) · [Generated safe Rust](safe-rust.md)

## Native runtime

Entries show the median for seed 20261102. The two-seed table retains the paired ratios and conservative 95% intervals for every workload, including first-failure, overlapping-copy and dispersed-hash controls. Units describe one call or the amount of original work performed inside it.

| Workload and unit | M5 Vive before → after | M5 Clang++ / Rust | Xeon Vive before → after | Xeon Clang++ / Rust |
|---|---:|---:|---:|---:|
| PCM s16le copy, ns/sample | 0.017 → 0.018 | 0.017 / 0.017 | 0.631 → 0.019 | 0.018 / 0.016 |
| 128-byte sum, ns/byte | 0.051 → 0.018 | 0.051 / 0.020 | 0.081 → 0.068 | 0.082 / 0.084 |
| Checked add, complete 8,192-byte call, µs | 3.92 → 0.394 | 2.63 / 2.47 | 7.89 → 1.50 | 5.09 / 4.00 |
| Checked add, middle refusal, µs/call | 1.96 → 0.212 | 1.27 / 1.13 | 3.77 → 0.702 | 2.51 / 2.26 |
| Checked add, first refusal, ns/call | 2.20 → 3.45 | 2.78 / 3.39 | 5.55 → 8.44 | 5.49 / 5.76 |
| Padded RGBA transpose, ns/pixel | 0.279 → 0.128 | 0.152 / 0.151 | 0.495 → 0.352 | 0.326 / 0.572 |
| Fused Sobel row, ns/pixel | 1.99 → 2.28 | 0.557 / 0.538 | 6.16 → 7.51 | 0.861 / 2.68 |
| Planar YUV420 to RGB0, ns/pixel | 2.00 → 2.05 | 1.83 / 1.18 | 3.80 → 3.83 | 3.07 / 1.81 |
| DefraDB LWW, ns/field block | 28.4 → 26.4 | 29.3 / 24.5 | 63.8 → 55.9 | 48.4 / 53.0 |
| Regolith forward copy, ns/byte | 0.381 → 0.382 | 0.438 / 0.382 | 0.373 → 0.383 | 0.666 / 0.582 |
| Reserved hash collisions, µs/lifecycle | 88.1 → 85.8 | 83.5 / 54.8 | 131 → 129 | 55.0 / 101 |
| Reserved dispersed hash, µs/lifecycle | 6.13 → 6.19 | 11.1 / 4.87 | 13.1 → 13.0 | 27.9 / 10.4 |

The Xeon PCM identity-copy path takes 2.8–2.9% of its previous time. M5 already executed a fast copy, and its new entry path adds about 7% on this hot packet. The two-view checked addition cuts complete and middle-refusal time by roughly 90% on M5 and 81% on Xeon. An immediate refusal costs about 1.3 ns extra on M5 and 2.9 ns on Xeon. The original error position and complete written prefix are part of each check.

The transpose case keeps the original input pitch and checks both complete and truncated outputs. Its paired runtime ratios are 0.45–0.46 on M5 and 0.73–0.74 on Xeon against the previous compiler. The independent 8×8 controls operate on the same 192×128 image. A separate MJPEG IDCT experiment compares the selected rank-three strip-mining schedules with scalar execution in the same compiler and records which scheduled loops actually ran for 8-bit, 12-bit, DC and short input. [IDCT runtime and execution coverage](idct.md)

The fused Sobel row grew 14–15% slower on M5 and 22–25% slower on Xeon. Both Vive revisions preserve the original fused binary32 arithmetic and all checked output bytes. The unified plan at `sobel_row ^6` chooses a counted scalar loop with fitted spans and a scalar fallback. Apple Clang reports that the checked pixel helper and early exits with memory writes prevent vectorization. The Vive objects contain scalar square roots. Clang vectorizes the independent C++ loop at width 16, and the C++ and Rust objects each contain packed four-float square roots on M5. The sampled workload checks four full interior rows from the original gray frame against stock FFmpeg output. [Packed Sobel and byte-sink work](https://github.com/vive-code-lang/vive/issues/284) · [Multiview preflight](https://github.com/vive-code-lang/vive/issues/279) · [Packed checked square roots](https://github.com/vive-code-lang/vive/issues/282)

DefraDB LWW became 7–8% faster on M5 and 9–11% faster on Xeon. Development worker replacements isolated the small counted loop at `cbor_key_at` and the bulk copy worker. The final checked-source entry proof keeps the byte-value validation and removes the repeated fitted-view check. The Regolith benchmark retains forward propagation on overlapping copies. Both M5 paired intervals cross one, and the two Xeon medians are within 3% of the previous compiler. The collision-heavy hash lifecycle shows a modest M5 reduction, while both Xeon intervals cross one. [Development ablations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/development.json.gz)

## Core compile time

The shared optimizer clock starts after source admission and concrete-root specialization. The complete callable C clock launches a fresh `nativeC` process and includes loading, checking, optimization, C generation and process exit. Linux pins the process through `taskset`. Each table entry is the median in milliseconds for seed 20261102. Worker rendering from prepared lowering, the second seed, and per-procedure phase clocks are available separately. [Compiler observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/compiler.tsv)

| Compile workload | M5 shared pass, ms | M5 complete export, ms | Xeon shared pass, ms | Xeon complete export, ms |
|---|---:|---:|---:|---:|
| Acyclic record field | 0.063 → 0.054 | 12.6 → 12.3 | 0.115 → 0.104 | 7.47 → 7.57 |
| 128-byte sum | 0.047 → 0.093 | 9.94 → 9.02 | 0.084 → 0.272 | 6.06 → 6.72 |
| PCM packet | 1.78 → 2.15 | 18.9 → 21.1 | 4.19 → 5.62 | 19.1 → 22.2 |
| Checked byte add | 0.086 → 0.160 | 11.3 → 11.5 | 0.173 → 0.511 | 6.23 → 7.14 |
| Sobel byte-row root | 0.618 → 0.840 | 13.5 → 13.3 | 1.48 → 2.11 | 9.07 → 9.92 |
| Planar conversion graph | 6.34 → 9.55 | 29.3 → 33.8 | 12.8 → 23.0 | 37.7 → 49.9 |
| Reserved constant hash | 0.962 → 1.66 | 17.5 → 19.2 | 2.30 → 4.01 | 18.0 → 21.0 |
| MJPEG IDCT | 0.431 → 0.817 | 11.1 → 11.5 | 1.18 → 2.46 | 7.63 → 9.35 |
| 24 small loops | 0.185 → 0.394 | 8.81 → 9.98 | 0.386 → 0.892 | 7.06 → 7.75 |
| 128 reads sharing one index | 13.2 → 1.64 | 22.2 → 11.1 | 24.8 → 3.45 | 33.1 → 11.6 |
| 144 dependence pairs, limit 128 | 0.174 → 0.254 | 10.1 → 10.5 | 0.363 → 0.620 | 5.81 → 6.69 |

The wide-field stress case performs 128 real reads at one advancing cursor. Sharing its phase table removes the previous repeated prefix scans. In the planar graph, the first implementation rebuilt the global literal-input solver 45 times in 11 cyclic workers. Its instrumented M5 solve cost about 0.45 ms per construction. Storing the result once per export reduced the development shared pass from about 24 ms to about 9.5 ms. The remaining difference includes topology, scalar facts and candidate preparation across the reachable graph. The separate hash-probe measurement follows the concrete private lookup worker and observes both its metadata extent and its occupied-cell proof. [Per-worker attribution](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/development.json.gz) · [Normal target decisions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/decisions.json.gz)

The warm-export study measures source loading, export from a checked source and the two together inside one process. The complete-export column also includes fresh process startup. This distinction matters most for small programs, where a sub-millisecond pass change can disappear into launch variation. The candidate stage clocks separate graph-wide callee effects and literal inputs from per-worker topology, facts, recipes, ordered and lane candidates, affine schedules and final selection.

## Downstream compilers and object size

The 31 independently compiled Vive benchmark objects contain 68,808 → 72,468 text bytes on M5 and 82,970 → 107,921 on Xeon. The table shows selected object text sizes and fresh Clang object-generation times, before → after. It uses the same flags and emitted source as the runtime cohort. Independent C++ and Rust object-generation clocks, all 31 text sizes and both seeds are in the raw table. [Downstream compiler observations](downstream.tsv)

| Kernel | M5 text bytes | M5 Clang, ms | Xeon text bytes | Xeon Clang, ms |
|---|---:|---:|---:|---:|
| PCM | 1,844 → 2,484 | 52.0 → 55.3 | 1,403 → 4,134 | 60.6 → 97.6 |
| Byte sum | 1,220 → 1,752 | 40.7 → 47.6 | 328 → 898 | 32.8 → 46.5 |
| Checked byte add | 440 → 776 | 41.1 → 62.7 | 493 → 1,033 | 43.8 → 87.6 |
| RGBA transpose | 2,596 → 908 | 55.6 → 45.7 | 1,187 → 15,582 | 46.7 → 943.2 |
| Sobel | 1,040 → 1,648 | 43.4 → 52.3 | 1,270 → 2,002 | 69.7 → 87.0 |
| LWW | 3,980 → 3,272 | 60.5 → 54.9 | 3,927 → 3,015 | 106.4 → 98.4 |
| Hash policies | 5,708 → 6,272 | 111.9 → 122.5 | 7,013 → 7,654 | 259.8 → 291.4 |

Generated Rust has a separate object-only clock on the same safe 128-byte sum entry. The pooled paired rustc cost rose 9.7% on M5 and 24.0% on Xeon. Its two native M5 intervals include parity. Xeon medians were 2.2% and 2.6% slower, with the second interval excluding parity. [Generated Rust clocks, object size and native controls](safe-rust.md)

## Historical selections and correctness

The pinned corpus contains 1,447 source files. The compiler admitted 1,290 and reproduced the other 157 source diagnostics. Across 38,701 public procedure attempts per target, both releases produced 9,027 successful C exports and 5,052 successful safe Rust exports. All original target rejection diagnostics matched. Emitted C text changed for 3,295 exports and Rust for 370. The 16 public C headers matched. Native qualification compiled 5,818 distinct-unit/profile objects on M5 and 10,584 on Xeon, including Clang, GCC and rustc. The independent records cover the reference executor, exact failure prefixes, strict floating point and Surface integration. [Qualification](qualification.json)

The full before ledger records each target status and the historical candidate producers. The after ledger covers every successful root with a historical candidate, 1,107 C and 224 Rust. Every corresponding concrete worker was available. It records 2,577 distinct historical anchors from 20 families and the new offers, selected entries, guards and reasons for rejection.

- Of 2,047 instruction or region anchors, 2,037 fall inside a selected offer in at least one target profile. Three Y4M byte runs overlap a selected lane plan. Six instances of the B-tree split counter retain the original scalar loop at the recorded anchor. The observable-continuation fixture is an irreducible component at ^5–15 and retains its original branches. The association uses original PCs and says which code region a recipe covers. [Historical anchors](historical-sites.tsv) · [Candidate and selection ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/after-selected-ledger.jsonl.gz)
- The other 530 anchors are caller-side fixed-trip inlining hints. The prepared worker still receives the Clang hint at 506 sites. At the remaining sites the checked callee already has a literal trip limit, six in 23 `composite_token` calls and four in one `count_until` call. [Caller decisions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/fixed-trip-calls.tsv.gz) · [Literal limits](literal-trip-fates.json)
- The 787 retained template witnesses across 437 baseline exports identify actual rendered text and its target guards. Preprocessing establishes which guards are active for each recorded compiler profile. Execution coverage comes from the separate runtime observations. [Baseline candidates and statuses](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/before-ledger.jsonl.gz) · [Rendered baseline sites](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/rendered-baseline.tsv.gz) · [Preprocessed target counts](rendered-targets.json)

## Reproduce

The native workload set is the 36 maintained shapes plus `opt-checked-byte-add-first`, `hash-policy-reserved-dispersed` and `ffmpeg-sobel-fused-row`. The case inputs were frozen at `4d4be38d2`. The compiler study includes the affine-budget case from that revision, and the object clock is at `67d52df56`. Use built Lean 4.19.0 Core checkouts at the two compiler revisions and the same benchmark harness for both arms.

```sh
./benchmarks/bench run '*' --prepared /tmp/vive-39-prepared --out /tmp/vive-native-a   --blocks 16 --sample-ms 2 --seed 20261102
./benchmarks/bench run '*' --built /tmp/vive-native-a --out /tmp/vive-native-b   --blocks 16 --sample-ms 2 --seed 7112026
./benchmarks/bench study core-indexed-range-planning -- --stage loops --all-cases   --before-core /path/to/before/core --core /path/to/after/core --seed 20261102   --report /tmp/vive-core-costs.json
python3 benchmarks/studies/core/range_planning/artifact_costs.py --built /tmp/vive-native-a   --case ffmpeg-sobel-fused-row --case opt-byte-range-sum --report /tmp/vive-downstream.json
```

Build the 39-case prepared directory with the suite's `prepare` command. Pass the 36 case IDs from `benchmarks/suite.toml`, the three diagnostic case IDs above, and the two checkout paths through `--before` and `--after`.

Native timings use 16 paired blocks of approximately 2 ms per arm and an untimed calibration for each case. Compiler timings use eight balanced AB/BA pairs per seed and eight in-process repetitions for isolated stages. The M5 Max uses Apple Clang 21.0.0 and rustc 1.96.0. The Xeon Platinum 8573C uses Clang 18.1.3 and rustc 1.88.0 on logical CPU 6. Native C and C++ use `-O3` with the host CPU target. The Rust controls use `opt-level=3`, `target-cpu=native` and `panic=abort`.

Native blocks and checksums. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/native-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/native-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/native-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/native-xeon-7112026.json.gz)

Shared optimizer, C worker rendering and complete exports. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/clock-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/clock-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/clock-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/clock-xeon-7112026.json.gz)

Warm source loading and export. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/warm-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/warm-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/warm-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/warm-xeon-7112026.json.gz)

Downstream compilers and text size. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/downstream-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/downstream-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/downstream-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/downstream-xeon-7112026.json.gz)
