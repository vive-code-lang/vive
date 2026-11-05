# Unified Core loop optimizer

The final compiler at `3b245f84b` shares fitted span checks with the original loop body. It recovers the fused Sobel regression seen at `44509ba67`. All 39 native shapes were measured against pre-loop Vive `794e55638`, Clang++ and Rust, using two paired seeds on Apple M5 Max and Intel Xeon Platinum 8573C. All 13 compiler inputs were measured separately on both hosts. [First integrated checkpoint](checkpoint-44509ba67.md)

## Native execution

The table gives seed 20261102 medians. The two-seed table retains all 39 shapes, paired ratios and conservative 95% intervals. The Vive columns run generated C. The control columns run the independent handwritten implementations. [All native timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/native.tsv)

| Workload and unit | M5 Vive before → final | M5 Clang++ / Rust | Xeon Vive before → final | Xeon Clang++ / Rust |
|---|---:|---:|---:|---:|
| PCM s16le copy, ns/sample | 0.018 → 0.019 | 0.019 / 0.018 | 0.619 → 0.019 | 0.016 / 0.016 |
| 128-byte sum, ns/byte | 0.051 → 0.020 | 0.051 / 0.020 | 0.085 → 0.075 | 0.085 / 0.086 |
| Checked add, 8,192 bytes, µs/call | 5.68 → 0.666 | 4.13 / 3.89 | 7.45 → 1.33 | 4.96 / 3.72 |
| Checked add, middle refusal, µs/call | 3.04 → 0.344 | 2.09 / 1.93 | 3.86 → 0.707 | 2.56 / 1.99 |
| Checked add, first refusal, ns/call | 2.22 → 3.37 | 2.73 / 3.28 | 4.99 → 8.00 | 5.15 / 5.04 |
| Padded RGBA transpose, ns/pixel | 0.284 → 0.128 | 0.148 / 0.149 | 0.429 → 0.315 | 0.286 / 0.515 |
| Fused Sobel row, ns/pixel | 1.99 → 1.79 | 0.552 / 0.534 | 5.08 → 4.43 | 0.722 / 2.23 |
| Planar YUV420 to RGB0, ns/pixel | 2.44 → 2.55 | 2.07 / 1.34 | 3.72 → 3.75 | 3.10 / 1.82 |
| DefraDB LWW, ns/field block | 40.2 → 33.0 | 36.4 / 30.1 | 63.4 → 56.7 | 44.4 / 49.0 |
| Regolith forward copy, ns/byte | 0.438 → 0.434 | 0.497 / 0.481 | 0.380 → 0.389 | 0.672 / 0.621 |
| Reserved hash collisions, µs/lifecycle | 87.2 → 85.2 | 83.6 / 54.3 | 128 → 120 | 57.9 / 101 |
| Reserved dispersed hash, µs/lifecycle | 6.13 → 6.29 | 11.1 / 4.87 | 11.2 → 11.6 | 23.5 / 9.14 |

The Xeon PCM identity copy runs at 0.029–0.030× its previous time. For full checked addition the ratio is 0.10–0.12× on M5 and 0.19–0.19× on Xeon. The first failing byte still pays entry setup, 1.54–1.62× and 1.51–1.53× respectively. These probes verify the exact written prefix and refusal position. On the already-fast M5 PCM copy, the two final medians are 7.6% and 8.1% slower than pre-loop. The first refusal and M5 PCM are the only native cases exceeding a 5% slowdown in both seeds with at least one interval above parity.

The padded transpose takes 0.45–0.46× and 0.73–0.73× the previous compiler’s time on M5 and Xeon. A separate MJPEG IDCT experiment isolates the selected rank-three strip-mining schedules and records actual horizontal and vertical execution for full 8-bit, full 12-bit, DC and short inputs. [IDCT runtime and coverage](idct.md)

### Sobel

The checked row now selects `shared-body span preflight` at `sobel_row ^6`. It proves the fitted windows once and enters the original checked lap. The preceding compiler emitted an extra counted copy of that lap, with separate labels and helper-call decisions. Sobel and planar conversion were the only two of 31 recompiled benchmark objects that changed between these two releases on either host. Every native case was retimed. [Selected and rejected offers](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/decisions.json.gz) · [Object comparison](3b245f84b/object-comparison.json)

| Matched Sobel arms, ns/pixel | Pre-loop | First integrated | Final | Clang++ | Rust | Final / integrated, two seeds |
|---|---:|---:|---:|---:|---:|---|
| M5 | 1.94 | 2.24 | 1.76 | 0.544 | 0.526 | 0.783 [0.780, 0.786] · 0.785 [0.782, 0.789] |
| Xeon | 5.70 | 7.07 | 4.92 | 0.813 | 2.45 | 0.699 [0.655, 0.724] · 0.710 [0.690, 0.756] |

All five arms check the same four original 1920-wide gray-frame rows against stock FFmpeg bytes. The final loop retains checked pixel-helper control flow. The independent C++ loop exposes the whole pixel computation and vectorizes at width 16 on M5. The ablation separates the shared-body benefit from helper inlining and the generic minimum clamp. [Sobel ablation](sobel.md) · [Multiview preflight](https://github.com/vive-code-lang/vive/issues/279) · [Packed stencil and byte sink](https://github.com/vive-code-lang/vive/issues/284) · [Checked packed square root](https://github.com/vive-code-lang/vive/issues/282)

## Core compile time

The pass clock starts after source admission and root specialization. Complete C export starts a fresh `nativeC` process and includes loading, checking, optimization, rendering and exit. The table gives milliseconds for seed 20261102. Separate warm clocks measure source loading and C export from a checked source. [All compiler timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/compiler.tsv)

| Input | M5 shared pass, ms | M5 complete export, ms | Xeon shared pass, ms | Xeon complete export, ms |
|---|---:|---:|---:|---:|
| Acyclic record field | 0.079 → 0.067 | 13.3 → 12.8 | 0.116 → 0.104 | 7.19 → 7.65 |
| Byte sum | 0.046 → 0.092 | 11.4 → 11.2 | 0.116 → 0.356 | 7.44 → 7.90 |
| PCM packet | 1.82 → 2.23 | 19.1 → 19.4 | 3.76 → 5.10 | 18.4 → 21.3 |
| Sobel byte-row root | 0.643 → 0.868 | 13.2 → 13.2 | 1.49 → 2.10 | 9.23 → 10.0 |
| Planar conversion graph | 6.58 → 9.84 | 28.9 → 32.5 | 13.4 → 23.9 | 39.7 → 51.0 |
| Reserved constant hash | 0.948 → 1.64 | 18.5 → 18.4 | 2.32 → 4.03 | 18.0 → 20.7 |
| MJPEG IDCT | 0.440 → 0.816 | 12.9 → 13.7 | 1.00 → 2.12 | 7.21 → 8.68 |
| 24 small loops | 0.178 → 0.373 | 11.7 → 12.0 | 0.383 → 0.782 | 6.42 → 7.31 |
| 128 reads sharing one index | 12.5 → 1.54 | 24.3 → 14.2 | 24.5 → 3.43 | 35.3 → 12.8 |
| 144 dependence pairs, limit 128 | 0.170 → 0.253 | 10.2 → 11.8 | 0.422 → 0.701 | 6.38 → 7.16 |

Sharing cursor phases makes the 128-read case much cheaper to compile. The planar graph originally performed 45 complete literal-input solves across 11 cyclic workers. The final planner computes the result once per export and reuses the header facts. Additional topology, facts and candidates still increase pass time on several small loops. The 144-pair case declines affine reordering before constructing dependence systems beyond its 128-pair budget. [Development attribution](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/development.json.gz) · [Final decisions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/decisions.json.gz)

## Downstream compilers and object size

These are Clang object-generation wall times with the native suite flags, in milliseconds. Executable text sizes refer to the emitted object. The full table records all 31 object sizes, plus Clang++, rustc and generated-C compilation clocks for nine representative kernels. Linking and execution have separate clocks. [Downstream observations](3b245f84b/downstream.tsv)

| Changed object | M5 text bytes, pre-loop → integrated → final | M5 Clang, pre-loop → final | Xeon text bytes, pre-loop → integrated → final | Xeon Clang, pre-loop → final |
|---|---:|---:|---:|---:|
| Sobel | 1,040 → 1,648 → 1,156 | 43.8 → 47.9 | 1,270 → 2,002 → 1,402 | 70.4 → 82.0 |
| Planar conversion | 1,864 → 1,832 → 1,832 | 78.0 → 78.6 | 2,315 → 2,225 → 2,193 | 140.6 → 148.2 |

The final `nativeRust` issuer reproduced the identical 1,251-byte safe byte-sum module measured at `44509ba67`. That source has independent two-seed native and rustc object clocks. Its M5 native intervals include parity, while Xeon shows a small slowdown in one seed. The pooled downstream rustc cost increased 9.7% on M5 and 24.0% on Xeon. [Generated Rust method and results](safe-rust.md)

## Qualification and reproduction

Final qualification covered 1,831 original source inputs and 39,378 public root attempts per backend, with 9,259 successful C exports, 5,149 safe Rust exports and 16 matching public headers. The corrected release changed 80 primary C exports and zero Rust exports versus the integrated checkpoint. The two-host run freshly compiled 742 changed unit/profile objects and reused 16,294 prior qualifications with identical emitted source, runtime, flags and compiler. [Final correctness and qualification](3b245f84b/qualification.json)

The historical planner ledger covers 1,447 original source files and 38,701 public root attempts per target. Its successful C and Rust exports retain 2,577 historical anchors across 20 candidate families. Every corresponding worker was located in the final compiler. The compact ledger identifies the selected recipe and its guards, or the reason for declining it. [Final selection ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/after-selected-ledger.jsonl.gz) · [Original candidates](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/before-ledger.jsonl.gz) · [Fixed-trip call hints](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/fixed-trip-calls.tsv.gz)

Use Lean 4.19.0 and the two compiler checkouts with the benchmark harness. The 39 native shapes comprise the 36 maintained cases and three additional diagnostics. Both native seeds use 16 balanced blocks at approximately 2 ms per arm. Compiler clocks use eight balanced pairs per seed and eight in-process repetitions for the isolated stages. Linux pins the driver and compiler clocks to logical CPU 6. M5 uses Apple Clang 21.0.0 and rustc 1.96.0. Xeon uses Clang 18.1.3 and rustc 1.88.0.

```python
import subprocess, tomllib
from pathlib import Path
suite = tomllib.loads(Path("benchmarks/suite.toml").read_text())
cases = [case for workload in suite["workload"] for case in workload["cases"]]
cases += ["opt-checked-byte-add-first", "hash-policy-reserved-dispersed", "ffmpeg-sobel-fused-row"]
subprocess.run(["./benchmarks/bench", "prepare", *cases, "--before", "/path/to/before",
                "--after", "/path/to/final", "--out", "/tmp/vive-39-prepared"], check=True)
```

```sh
./benchmarks/bench run '*' --prepared /tmp/vive-39-prepared --out /tmp/vive-native-a --blocks 16 --sample-ms 2 --seed 20261102
./benchmarks/bench run '*' --built /tmp/vive-native-a --out /tmp/vive-native-b --blocks 16 --sample-ms 2 --seed 7112026
./benchmarks/bench study core-indexed-range-planning -- --stage loops --all-cases --before-core /path/to/before/core --core /path/to/final/core --report /tmp/core-costs.json
```

Native blocks and checksums. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/native-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/native-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/native-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/native-xeon-7112026.json.gz)

Direct five-arm Sobel comparison. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/sobel-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/sobel-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/sobel-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/sobel-xeon-7112026.json.gz)

Shared optimizer, C worker rendering and fresh export. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/clock-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/clock-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/clock-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/clock-xeon-7112026.json.gz)

Warm source loading and export. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/warm-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/warm-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/warm-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/warm-xeon-7112026.json.gz)

Downstream compilers and object sizes. [M5 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/downstream-m5-20261102.json.gz) · [M5 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/downstream-m5-7112026.json.gz) · [XEON 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/downstream-xeon-20261102.json.gz) · [XEON 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/3b245f84b/downstream-xeon-7112026.json.gz)
