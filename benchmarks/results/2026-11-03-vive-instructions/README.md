# Vive-authored CPU instructions

The accelerated SHA-1, SHA-256 and IEEE CRC32 implementations compile from Vive. Each selected native export linked with its generated translation unit and the usual Core runtime. The comparative C++ and Rust arms retained their existing hardware controls. The prior Vive arm used the earlier issued binary for the same case and host.

All 113 catalog shapes passed on Apple M5 Max and Intel Xeon Platinum 8573C. A clean preparation at `41280f54b` emitted byte-identical C for the 33 kernel modules outside the three accelerated implementations, compared with the [previous qualification](../2026-11-03-library-providers/README.md).

## Native execution time

Each pair used the same case, inputs and iteration count, with randomized arm order. Two seeds (4307 and 9031) each ran 24 blocks with a 4 ms sample target. The Xeon ran on logical CPU 6. Both Vive implementations and the C++ controls used Clang 22.1.8. Rust 1.97.1 used LLVM 22.1.6. The table gives the mean of the two run medians. DocID uses ns per stored seed and the other cases use ns per input byte.

| CPU | Workload | Earlier Vive (C leaf) | Direct Vive | C++ | Rust |
|---|---|---:|---:|---:|---:|
| M5 Max | Stored UUIDv5 | 84.97 | 43.64 | 85.57 | 85.17 |
| Xeon | Stored UUIDv5 | 117.28 | 118.05 | 110.42 | 110.94 |
| M5 Max | SHA-256, 334 bytes | 0.364 | 0.317 | 0.356 | 0.355 |
| Xeon | SHA-256, 334 bytes | 0.824 | 0.815 | 0.817 | 0.807 |
| M5 Max | CRC32, 63 bytes | 0.077 | 0.070 | 0.086 | 0.084 |
| Xeon | CRC32, 63 bytes | 0.518 | 0.519 | 0.345 | 0.370 |
| M5 Max | CRC32, 1,472 bytes | 0.082 | 0.082 | 0.083 | 0.082 |
| Xeon | CRC32, 1,472 bytes | 0.041 | 0.040 | 0.040 | 0.040 |
| M5 Max | CRC32, 65,536 bytes | 0.088 | 0.088 | 0.088 | 0.088 |
| Xeon | CRC32, 65,536 bytes | 0.039 | 0.039 | 0.038 | 0.038 |

On Xeon, the first direct SHA-256 loop took about 1.56× the previous time on both seeds. A separate paired run found that moving schedule expansion ahead left it at 1.116 ns/byte. Clearing the upper vector lanes before that loop brought it to 0.702 ns/byte, as did forcing the loop out of line (0.704). The shipped version issues `vzeroupper` in a separate Vive instruction leaf for AVX builds. Short x86 CRC32 still spends time finishing the 15-byte tail in portable code.

## What was checked

Disassembly confirmed `sha1c`, `sha256h` and `crc32x` on Arm, and `sha1rnds4`, `sha256rnds2` and `pclmulqdq` on x86. Baseline x86 builds exercised the runtime feature check. SHA validation covered the entire streaming context, digest, split updates, native-disabled fallback and refusal frames. All 513 unaligned CRC input extents from zero through 512 bytes matched zlib with varied seeds. A WASI build executed all three checked fallbacks. A RISC-V cross-build assembled an independent `addi` example; execution was measured on Arm and x86 only.

The DefraDB materializer built four single-object Rust port archives. The canonical block hash, tombstone, block verification and 16 DocID integration tests passed. The FFmpeg build also encoded an RGB24 image whose PNG chunk checksums and uncompressed scanlines matched independently. The application checks cover correctness. The timings above measure the isolated workloads.

[Raw paired samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-vive-instructions/samples.json.gz) · [Core instruction syntax and trust boundary](../../../core/spec/SPEC.md#native-assembly) · [SHA-256 implementation](https://github.com/vive-code-lang/vive/blob/41280f54bcd4cad6fab44d704f97fc82f41bcea3/ports/defradb/sha256/instructions.vive)
