# Target-neutral Core lowering

Whether a program may eliminate a bounds check, replay a group of iterations or transpose a disjoint view depends on Core semantics. Which instructions, registers and physical vector widths implement those operations depends on the deployment target. Core emits size and speed plans, counted loops, bounded memory operations, fused arithmetic and explicit permutations. It accepts workload histories and code-growth budgets. Native flags now reach Clang without a competing CPU, cache or register model in Core. The strict floating-point host adapter still reads and restores platform control registers because admission depends on trap and subnormal modes. [Worker selection](../../../core/Vive/Core/Native/WorkerSelection.lean) · [Host controls](../../../core/runtime/ieee_control.h)

## Native runtime

Both compilers exported the same sources at `d381881b7`. The earlier compiler came from `250fc0eaf` and the newer compiler from `4d91c4252`. On each host the same upstream Clang 22.1.8 release compiled Vive C and C++ at `-O3` for the native CPU. Rust 1.97.1 used LLVM 22.1.6 with its native target enabled. Each of two seeds interleaved 16 blocks of all four arms. Every catalog case passed on the M5 Max and Xeon Platinum 8573C. A subsequent fix at `ef166fa31` isolated generated names from foreign symbols. The three affected catalog exports produced byte-identical objects with Clang 22 on both machines.

| Workload | M5 new / old time, two seeds | Xeon new / old time, two seeds |
| --- | ---: | ---: |
| 106 cases, equal-weight geometric mean | 0.994 / 0.996 | 1.015 / 1.017 |
| SHA-256, standalone checked port | 1.067 / 0.964 | 5.307 / 5.219 |
| SHA-256, port with native compression | 1.001 / 1.001 | 0.996 / 1.002 |
| SHA-1, stored DocID v5 | 0.919 / 0.912 | 2.750 / 2.773 |
| Fused Sobel row | 1.046 / 1.049 | 1.088 / 1.072 |

The geometric mean weighs each benchmark shape equally. The two standalone SHA cases account for every Xeon regression above 10% in both seeds. Both ordinary C exports implement the SHA rounds with integer operations. Clang emitted SHA instructions in the explicitly linked provider object on each machine. The checked port owns length validation, padding, byte counts, digest publication and fallback. The provider consumes a borrowed context and complete compression blocks. It adds no external library. [Port entry points](https://github.com/vive-code-lang/vive/blob/d381881b7892b829d878e67a7a73016b16305f90/ports/defradb/sha256/native.vive) · [Provider](https://github.com/vive-code-lang/vive/blob/d381881b7892b829d878e67a7a73016b16305f90/ports/defradb/sha256/native.c)

| 334-byte SHA-256 parent, ns/byte | Ordinary Vive | Vive with native compression | C++ with native compression | Rust with native compression |
| --- | ---: | ---: | ---: | ---: |
| M5 Max | 2.582 | 0.360 | 0.355 | 0.353 |
| Xeon 8573C | 3.790 | 0.715 | 0.711 | 0.715 |

These times average the two per-seed medians. All four implementations return the complete observable state. The two Vive cases use the same parent, driver, canaries, controls and expected digest. [Per-case medians and intervals](runtime.tsv) · [Paired raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-target-neutral/runtime.json.gz)

A separate reflected IEEE CRC32 experiment varied the input from 8 bytes to 64 KiB and checked the full result against zlib. Core emits slicing tables for certified linear functions. On 64 KiB, M5 time fell from 1.812 to 0.352 ns/byte. Xeon time rose from 0.036 to 0.423 ns/byte compared with its former carry-less multiplication kernel. At 63 bytes Xeon improved from 2.432 to 0.882 ns/byte. This crossover matters for applications with large checksum buffers. LLVM 22's CRC loop recognizer can build a lookup table. The tested backend did not recover the old hardware folding sequence. [CRC samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-target-neutral/crc.json.gz) · [LLVM 22 CRC lowering](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/llvm/lib/Transforms/Scalar/LoopIdiomRecognize.cpp#L1542-L1580)

## Compiler time and correctness

Across 17 M5 inputs, the median new/old ratio for complete command-line C export was 0.997 and 0.970 in the two seeds. Isolated optimization measured 0.998 and 0.993, and C worker construction measured 0.990 and 0.987. [Compiler timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-target-neutral/compiler.tsv) · [Raw compiler observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-target-neutral/compiler.json.gz)

Both hosts passed the Lean audit, loop and host integration checks, 67,250 word-narrowing outcomes, byte-fold frame comparisons and the floating-point replay check. Provider tests compared all 104 context bytes after streaming updates and after finalization, checked the digest independently, and exercised a declining provider and invalid inputs. An explicit handwritten rotate instruction called through the trusted foreign ABI returned the expected word for 4,096 calls on each CPU.

Three standalone exports also compiled for baseline x86-64, RISC-V 64, big-endian PowerPC64 and WASI using Zig 0.15.2's Clang driver. WASI executed nine known-output SHA-256 cases. Runtime timings in this report cover the M5 and Xeon.

To repeat the full native comparison, pass the two built checkouts to `benchmarks/bench prepare '*'`. Pass its directory to `benchmarks/bench check '*' --prepared DIR` with the chosen `--cc`, `--cxx` and `--rustc`, then time the products with `benchmarks/bench run '*' --built BUILD_DIR --blocks 16 --sample-ms 2`. The native SHA case can also be run alone as `defradb-sha256-parent-native`.
