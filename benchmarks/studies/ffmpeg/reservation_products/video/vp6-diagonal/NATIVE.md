# VP6 four-tap code on M5 and Xeon

Each native call filters one original 8×8 VP6 block into a pitched output and writes its 88-byte horizontal intermediate. The two case IDs separate 96 positive-pitch and 48 negative-pitch calls. Two balanced 12-block timing seeds per host ran the same linked libraries and checked the same source corpus. Ratios below are selected checked time divided by the named control time. [Native inputs and controls](../../../../../cases/ports/ffmpeg/video/video_vp6_diagonal) · [Registered decoder and DSP observations](README.md)

| Host and control | Positive pitch, two seeds | Negative pitch, two seeds |
| --- | --- | --- |
| M5 / Rust | 2.333, 2.329 | 2.376, 2.372 |
| M5 / Clang++ | 0.659, 0.674 | 0.684, 0.705 |
| Xeon / Rust | 1.726, 1.698 | 1.728, 1.701 |
| Xeon / Clang++ | 2.140, 2.151 | 2.131, 2.171 |

Before/after timing remained unresolved for both pitch signs on both hosts. The M5 checked objects matched byte-for-byte. The Xeon checked objects had the same 1,312-byte text section. All four controls use the same public entry, size and alias validation, historical weights, complete destination and scratch checks. [Per-PC observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-native-isa.json.gz)

| Linked target and arm | Instructions per block | Arithmetic in the hot rows |
| --- | ---: | --- |
| M5 checked, both issuers | 1,496 | General-register packed arithmetic, including `madd x` |
| M5 Clang++ | 2,527 | Scalar `madd w` and `mul w` |
| M5 Rust | 826 | NEON widening and signed multiply-accumulate, including `ushll`, `smull` and `smlal` |
| Xeon checked, both issuers | 1,510 | 76 `vpmullq` instructions per block |
| Xeon Clang++ | 737–739 | 76 `vpmaddwd` instructions per block |
| Xeon Rust | 870 | 65 `vpmaddwd` and 11 `vpmulld` instructions per block |

The original Core source filters the even and odd byte lanes separately in packed words and combines them at the store. On M5 it does 76 caller-buffer reads and 19 writes per block. Rust has the same counts and executes 432 instructions with NEON lane operands. Clang++ does 608 reads and 152 writes. On Xeon the checked packed path keeps 64-bit vector multiplies and their shifts and masks. The native controls use signed pairwise 16-bit multiply-adds. These instruction paths identify a target-specific lowering experiment. Instruction counts alone do not predict its wall-time gain. [Original packed source](source/ports/ffmpeg/vp6/models/four_tap.vive)

The M5 counts come from functional execution of the linked Mach-O libraries in Unicorn 2.1.4 with Capstone 5.0.7. The Xeon counts come from hardware single-stepping of the linked matrix ELFs on a Xeon Platinum 8573C. Every call compared all 64 output pixels, the 88 scratch bytes and the destination row guards. All 96 positive-pitch Xeon Clang++ calls used 739 instructions, while negative pitch used 737–739. These diagnostics have separate receivers from the hardware timers. [AArch64 observer](../native_arm64.py) · [x86-64 observer](native_x86.c)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/video/native_arm64.py diagonal --native "$M5_BUILD/native/video_vp6_diagonal" --input benchmarks/cases/ports/ffmpeg/video/video_vp6_diagonal/blocks.bin --output arm64-counts.json
clang -O2 benchmarks/studies/ffmpeg/reservation_products/video/vp6-diagonal/native_x86.c -ldl -o /tmp/vp6-count
/tmp/vp6-count "$XEON_BUILD/native/video_vp6_diagonal/after.so" vive_bench_video_vp6_diagonal benchmarks/cases/ports/ffmpeg/video/video_vp6_diagonal/blocks.bin
```

The production scalar callback already improved over the previous FFmpeg C diagonal body, from 3,075 to 2,142 guest instructions. Normal x86 dispatch still reached FFmpeg's 426-instruction SSE2 callback. Complete 12-frame decoder comparisons were close to the matched previous and stock programs. A lowering experiment should preserve those paths, both pitch signs, the complete scratch output and short-view behavior while measuring the native control comparisons again. [Registered results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-products.json.gz)

The six slower diagonal comparisons are tracked in [issue #233](https://github.com/vive-code-lang/vive/issues/233). [ISA receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/vp6-diagonal-native-isa.json.gz)
