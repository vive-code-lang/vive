## First comparison of registered RGB24 loops

The first candidate reads the RGB triple of a repeat command once. It remains an experiment because Linux mixed and literal frames regressed. Literal runs advance through the source three bytes at a time. Both paths use the ordinary checked 24-bit store. The command preflight, frame classification and FFmpeg’s previous-frame ownership are identical across the checked variants. [Original packet implementation](https://github.com/vive-code-lang/vive/blob/e0ef85cc40af98180965efd6a411c82dcdf320e7/ports/ffmpeg/qtrle.vive) · [FFmpeg 8.1.1 RGB24 decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrle.c)

### Apple M5 Max

With a released previous frame, the one-read decoder took 2.53 µs per 160×90 repeat-key frame and 46.98 µs at 640×360. Stock took 4.08 and 70.70 µs. With the previous frame held, the one-read decoder took 3.13 and 52.27 µs, compared with 4.74 and 89.30 µs for stock. The original Vive implementation took 1.26–1.33× stock time across those cells.

Each cell below gives the median of 24 within-round elapsed-time ratios, with the interquartile range in brackets. A smaller ratio is faster. Each size and ownership policy saw every possible ordering of stock, the original Vive program, the one-read one-read loop, and an explicit four-pixel packed-store loop. The AVCodec decoder ran on a single thread. Setup, I/O, a priming key when required and a warm trace preceded each timed interval. Timing includes the send/receive calls, three sampled pixels and frame release or retention. [All 1,920 observations, elapsed nanoseconds, checksums and execution orders](m5-rounds.json)

| Size | Encoded trace | One-read / stock, released | One-read / stock, held | One-read / original Vive, released | One-read / original Vive, held |
| --- | --- | ---: | ---: | ---: | ---: |
| 160×90 | literal-key | 0.139 [0.134, 0.143] | 0.171 [0.165, 0.185] | 0.561 [0.550, 0.587] | 0.612 [0.596, 0.653] |
| 160×90 | repeat-key | 0.618 [0.530, 0.637] | 0.656 [0.600, 0.703] | 0.438 [0.398, 0.472] | 0.504 [0.457, 0.523] |
| 160×90 | delta | 1.084 [1.065, 1.108] | 1.012 [0.979, 1.037] | 1.049 [1.012, 1.069] | 1.011 [0.976, 1.029] |
| 160×90 | duplicate | 1.025 [1.006, 1.070] | 1.023 [0.971, 1.055] | 1.007 [0.987, 1.035] | 1.016 [0.973, 1.028] |
| 160×90 | mixed | 0.182 [0.176, 0.185] | 0.272 [0.268, 0.277] | 0.623 [0.603, 0.637] | 0.731 [0.716, 0.745] |
| 640×360 | literal-key | 0.113 [0.104, 0.121] | 0.127 [0.123, 0.158] | 0.434 [0.409, 0.458] | 0.465 [0.434, 0.486] |
| 640×360 | repeat-key | 0.661 [0.623, 0.692] | 0.591 [0.549, 0.638] | 0.486 [0.467, 0.520] | 0.456 [0.423, 0.488] |
| 640×360 | delta | 1.082 [1.041, 1.116] | 0.999 [0.824, 1.038] | 1.041 [1.017, 1.070] | 1.000 [0.934, 1.014] |
| 640×360 | duplicate | 1.035 [1.005, 1.072] | 1.046 [1.014, 1.082] | 1.017 [0.981, 1.075] | 1.031 [0.997, 1.058] |
| 640×360 | mixed | 0.118 [0.114, 0.128] | 0.189 [0.184, 0.218] | 0.445 [0.423, 0.465] | 0.574 [0.504, 0.625] |

Released sparse deltas took 173.3 ns at 160×90 and 173.8 ns at 640×360. The original Vive program took 164.2 and 167.8 ns. At 640×360 with an earlier frame held, preserving unchanged rows dominated the update, with medians of 25.77 µs one-read and 26.07 µs original. Duplicate ratios relative to original ranged from 1.007× to 1.031× with interquartile ranges including 1.0. Literal and mixed traces improved at both sizes and under both ownership policies.

The explicit packing control formed four RGB copies and issued one checked 64-bit and one 32-bit big-endian store, then wrote the remaining zero to three pixels. Its repeat-key time was 1.12–1.37× stock on the M5. Ordinary three-byte writes gave Clang a loop it could vectorize. In the one-read AArch64 binary, long repeated fills use paired NEON-register stores for 96 output bytes per iteration. The original binary had no such stores in its packet routine. The stock build enabled the normal AArch64 acceleration; FFmpeg 8.1.1’s QTRLE path itself uses integer loads and stores. [Packed control patch](packed-repeat.patch)

All four variants matched 364,262,400 RGB output bytes across 992 decoded frames on the ten identical stock-encoded traces. The original and both candidate Vive builds separately passed 123 direct cases, 180 additional tail/stride/extent cases, 4,096 ASan/UBSan packets, stateful rejection with a held previous frame, recovery on a later delta and key frame, and both upstream FATE targets. The official 24-bit QuickTime movie matched stock in all 1,958,400 output bytes. A forced refusal in the registered planner produced no frame. [Functional measurements and trace receipts](m5-checks.json)

### Intel Xeon Platinum 8573C

A fresh Linux Lean 4.19.0 compiler from the same Core revision produced byte-identical C for both exports of all three checked programs. The stock and checked registered binaries were built with Ubuntu Clang 18.1.3 at `-O3`. Every timer process was pinned to CPU 72, physical core 36 in NUMA node 1; the sibling was CPU 73. Each variant matched all 364,262,400 qualified RGB bytes across the same cohorts. Held output and malformed recovery, two upstream FATE cases, and 4,096 ASan/UBSan packets per checked variant passed. This system’s Clang installation lacked sanitizer runtimes, so GCC 13.3 compiled the sanitizer-only guards. [Linux functional evidence](linux-checks.json) · [Linux raw timing and affinity](linux-rounds.json)

The one-read loop cut repeat-key time to 0.554–0.635× the original Vive implementation, but it still took 1.67–1.99× stock. Its literal-key frames regressed to 1.16–1.20× original Vive; mixed frames took 1.12–1.19× original. All eight corresponding interquartile ranges fell above 1.0. Released sparse deltas were 0.992× and 0.994× original at the two sizes. The one-read/three-byte literal loop is preserved as a control after the better-performing literal word-copy implementation was selected.

### Reproduce

Follow the [reproduction commands](README.md#reproduce) with `prepare.py --experiment first`. Pass `cached` and `packed` in place of `overlap` and `stripe` when invoking the timing runner. The [one-read control](one-read.patch) applies to the exact original Vive source; the [four-pixel control](packed-repeat.patch) applies to that one-read source.
