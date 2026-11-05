# Portable and native library implementations

Vive, C++ and Rust ran the same 113 timed shapes on Apple M5 Max and Xeon Platinum 8573C. Each shape passed its correctness witness in all three arms on both machines. The Vive source and issued inputs came from `87faae5a6`. The preparation manifest recorded an untracked results draft. A clean preparation at `4fb3e1e36` reproduced every issued workload and runtime file byte for byte, with the same case catalog and Core tree. Each host used Clang and Clang++ 22.1.8 and rustc 1.97.1 with LLVM 22.1.6. Core emitted the same C for each host. Each host then compiled it for its own CPU.

## Execution time

The full runs used two randomization seeds, 16 paired blocks per shape and a 2 ms target. The ten hash and checksum shapes were also timed on their own with two seeds, 24 blocks and a 4 ms target. Xeon runtime measurements used CPU 6. Rows below give the mean of the two focused run medians. DocID units are ns per stored UUIDv5 seed. The remaining rows use ns per input byte.

| Workload | CPU | Vive portable | Vive native | C++ native | Rust native |
|---|---|---:|---:|---:|---:|
| UUIDv5, 59-byte stored CID | M5 Max | 180.38 | 84.16 | 84.33 | 84.25 |
| UUIDv5, 59-byte stored CID | Xeon | 291.68 | 104.62 | 98.13 | 98.23 |
| SHA-256, 334-byte parent | M5 Max | 2.574 | 0.359 | 0.354 | 0.352 |
| SHA-256, 334-byte parent | Xeon | 4.148 | 0.775 | 0.749 | 0.729 |
| IEEE CRC32, 63 bytes | M5 Max | 0.262 | 0.079 | 0.085 | 0.086 |
| IEEE CRC32, 63 bytes | Xeon | 0.581 | 0.463 | 0.295 | 0.315 |
| IEEE CRC32, 1,472 bytes | M5 Max | 0.328 | 0.080 | 0.080 | 0.080 |
| IEEE CRC32, 1,472 bytes | Xeon | 0.430 | 0.037 | 0.038 | 0.037 |
| IEEE CRC32, 65,536 bytes | M5 Max | 0.342 | 0.085 | 0.084 | 0.085 |
| IEEE CRC32, 65,536 bytes | Xeon | 0.449 | 0.037 | 0.035 | 0.037 |

Portable controls use independent compression rounds or CRC tables. All three native controls have access to the same C provider. The CRC provider reports how many bytes it processed. On AArch64 it can finish a short input with byte CRC instructions. On x86 a single folding lane consumes the 48-byte prefix of the short case, and the checked update handles the remaining 15 bytes. Four lanes process longer stripes. For the original four-lane-only implementation, the same two focused Xeon seeds averaged 0.638 ns/byte on that native case. The first version fell back to checked code for the entire input.

## Compile time

Each sample starts a fresh `nativeC export` process with warm files and discards emitted C on stdout. Within each workload the two profiles ran in random order for 17 repetitions after warmup. Times include parsing, checking, optimization and rendering. The native C compiler and linker run separately.

| Export | M5 portable / native (ms) | Xeon portable / native (ms) |
|---|---:|---:|
| docid | 13.24 / 13.82 | 13.68 / 13.71 |
| sha256 | 15.20 / 15.32 | 17.32 / 17.80 |
| crc | 13.21 / 13.60 | 12.55 / 12.93 |

## Checks and reproduction

The SHA checks compare every byte of streaming context and final digests after split updates, forced provider refusal, padding boundaries and count overflow. Both hosts passed. A selected-module WASI build exercised all three checked fallbacks. All 513 input lengths from 0 through 512 matched zlib on x86 with independently varied CRC seeds. PNG chunk checks cover corrupt and truncated data and blockstore checks cover record replay. The M5 media CLI encoded an RGB24 image whose scanlines and chunk checksums matched an independent decoder. Both full Linux blockstore libraries opened and reopened the same journal. The pinned Rust port builder selected the providers for four static archives. On M5 its Rust 1.99.1 integration tests passed for the canonical block hash, full hash-on-read comparison, all 16 DocID cases and the original tombstone encoding. End-to-end throughput of a database or video transcode was outside these measurements.

Use `benchmarks/bench check 'crc32-*' 'db-docid-v5-*' 'defradb-sha256-parent*' --after "$PWD" --out /tmp/vive-provider-check --cc /path/to/clang --rustc /path/to/rustc`, then `benchmarks/bench run '*' --built /tmp/vive-provider-check --out /tmp/vive-provider-run --seed 81221 --blocks 24 --sample-ms 4`. The suite case manifest declares the portable module, optional implementation and provider sources. Selecting a provider in an application uses the same nativeC module and trust flags.

[Per-case results](runtime.tsv) · [Raw runtime samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-library-providers/runtime.json.gz) · [Raw export timings](export.json) · [Native build flags](../../../core/README.md)
