# RGB24 QuickTime Animation decode loops

The Vive decoder reads a repeated RGB color once. Eight copies fit into three little-endian 64-bit words, which start on the red, blue and green bytes respectively. Short runs and the final zero to seven pixels use checked three-byte stores. For literals the wire and frame byte order already match, so the decoder copies complete eight-byte words and finishes the remaining bytes. Packet preflight, previous-frame ownership and both public function signatures are unchanged. [Vive packet implementation](../../../qtrle.vive) · [Pinned stock decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrle.c)

The selected code took 0.33–0.58× stock time for pure repeat-key frames on Apple M5 Max and 0.59–0.79× on an Intel Xeon Platinum 8573C. Relative to the original Vive program, all literal and mixed traces improved on both hosts. For a 640×360 repeat key with the previous frame released, the M5 medians were 24.5 µs selected, 100.4 µs original and 72.8 µs stock. Xeon medians were 55.9 µs selected, 318.1 µs original and 95.8 µs stock.

Each cell shows the median selected/stock elapsed-time ratio and its interquartile range. Each host has 24 paired blocks for each shape and retention policy. All 24 orders of stock, original Vive and two checked candidates occur once per cell. Each interval includes FFmpeg’s registered `avcodec_send_packet` and `avcodec_receive_frame`, a three-pixel sum and frame release or retention. Setup, packet I/O and the warm trace precede timing. [M5 raw nanoseconds, order, sums and ratios](selected-m5-rounds.json) · [Xeon raw nanoseconds, CPU affinity, order, sums and ratios](selected-linux-rounds.json)

| Size | Stock-encoded trace | M5 released | M5 held | Xeon released | Xeon held |
| --- | --- | ---: | ---: | ---: | ---: |
| 160×90 | literal-key | 0.123 [0.119, 0.131] | 0.149 [0.146, 0.151] | 0.636 [0.633, 0.664] | 0.682 [0.658, 0.692] |
| 160×90 | repeat-key | 0.409 [0.399, 0.427] | 0.491 [0.478, 0.515] | 0.747 [0.715, 0.769] | 0.793 [0.771, 0.811] |
| 160×90 | delta | 1.063 [1.030, 1.111] | 1.024 [0.991, 1.040] | 1.154 [1.133, 1.177] | 1.029 [1.011, 1.054] |
| 160×90 | duplicate | 0.996 [0.969, 1.031] | 1.027 [0.983, 1.073] | 1.029 [1.015, 1.094] | 1.031 [0.994, 1.051] |
| 160×90 | mixed | 0.170 [0.162, 0.177] | 0.259 [0.248, 0.269] | 0.682 [0.673, 0.710] | 0.785 [0.772, 0.810] |
| 640×360 | literal-key | 0.117 [0.110, 0.128] | 0.150 [0.145, 0.158] | 0.744 [0.724, 0.770] | 0.781 [0.750, 0.805] |
| 640×360 | repeat-key | 0.331 [0.317, 0.345] | 0.581 [0.524, 0.706] | 0.590 [0.572, 0.610] | 0.654 [0.643, 0.674] |
| 640×360 | delta | 1.061 [1.036, 1.093] | 1.018 [0.986, 1.072] | 1.140 [1.109, 1.184] | 0.995 [0.955, 1.067] |
| 640×360 | duplicate | 1.041 [1.018, 1.064] | 0.999 [0.956, 1.052] | 1.039 [1.018, 1.061] | 1.014 [0.992, 1.065] |
| 640×360 | mixed | 0.128 [0.122, 0.141] | 0.202 [0.193, 0.244] | 0.719 [0.695, 0.738] | 0.823 [0.776, 0.851] |

Relative to the original Vive program, released sparse deltas took 1.007× and 1.028× on the M5 at 160×90 and 640×360. Separate median times increased from 168.6 to 171.7 ns and from 173.0 to 179.9 ns. The corresponding Xeon paired ratios were 0.970× and 0.949×. Held sparse deltas and duplicates stayed within 3% of their original paired medians on both hosts. These packets consume enough AVFrame and dispatch work that the complete decoder can still take longer than stock.

The other finalist copied literals the same way and filled repeated pairs with overlapping eight-byte writes advancing six bytes. This version was faster for a held 640×360 repeat key on M5, at 0.426× stock versus 0.581× for the selected version. It took 1.11–1.22× stock on all four Xeon repeat cases. A first attempt that only cached the RGB color made Xeon literal and mixed traces 12–20% slower than the original Vive program. [Overlapping-store control](overlap.patch) · [First comparison with full results on both hosts](first-comparison.md)

## Correctness and controls

Both final candidates and both controls emitted every expected RGB byte on each host, including two successive cycles of sparse deltas, duplicates and ordinary mixed traffic. That covers 992 output frames and 364,262,400 compared bytes per host. Each final candidate passed 123 direct checks, 180 run-edge/short-plane checks, 4,096 ASan/UBSan inputs, held-frame rejection/recovery on both stride signs, and forced refusal in the real registered callback. Both official FATE targets passed. The external 34-frame `aletrek-rle.mov` matched stock across all 1,958,400 decoded bytes. The packet logic gives a refusal before any writes when a later command is malformed. [M5 functional evidence](selected-m5-checks.json) · [Xeon functional evidence](selected-linux-checks.json) · [Registered AVFrame ownership and scope](../../../upstream/qtrle.md)

Stock FFmpeg is n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The original Vive source is `e0ef85cc40af98180965efd6a411c82dcdf320e7`. Fresh macOS and Linux Core compilers at `dee9f233215f6cc3dc9108aa9e685c7271cca4aa`, built with Lean 4.19.0, emitted byte-identical C for the same programs. Both production entry points emit the exact C of the measured winner. Every checked variant on a host uses the same FFmpeg objects. The M5 run used Apple Clang 21 and the Xeon run used Ubuntu Clang 18.1.3, both at `-O3`. On Xeon, each timed process was pinned to CPU 72, physical core 36, NUMA node 1; its sibling is CPU 73. GCC 13.3 built the Linux sanitizer-only executable because the installed Clang lacked its sanitizer runtimes. Each final host run recorded 1,920 observations and 5,172,672 frame decodes. [Stock-encoded corpus and pixel mix](../qualified-traces.json) · [Registered AVCodec timing loop](../../../upstream/qtrle_timing.c)

## Reproduce

Use the published source and a clean Core build at the revision above. Set `native` to its `nativeC` executable, `pinned_core` to its Core directory and `fate_samples` to an upstream sample root containing `qtrle/aletrek-rle.mov`. The FFmpeg builder expects the pinned n8.1.1 archive in the local research cache. Preparation checks pixels and runs FATE and sanitizers before timing.

```sh
ref=.research-cache/ffmpeg/vive-qtrle
work=.research-cache/ffmpeg/qtrle-repeat-rerun
opt=ports/ffmpeg/results/qtrle/opt
python3 ports/ffmpeg/upstream/qtrle_build.py --native-c "$native"
python3 ports/ffmpeg/qtrle_timing.py prepare --out "$ref" --report "$ref/bench/qualified.json"
python3 "$opt/prepare.py" --reference "$ref" --work "$work" --native-c "$native" \
  --runtime "$pinned_core/runtime" --samples "$fate_samples"
python3 "$opt/measure.py" --qualified "$work/qualified.json" --traces "$ref/bench" \
  --binary stock "$work/driver-stock" --binary baseline "$work/driver-baseline" \
  --binary overlap "$work/driver-overlap" --binary stripe "$work/driver-stripe" \
  --report "$work/rounds.json"
```

Pass `--sanitizer-cc gcc` to preparation to reproduce the split Linux sanitizer toolchain. Prefix the timing command with `taskset -c 72` for this f89 host. Raw rows call the selected three-word loop `stripe` and the alternate two-pixel loop `overlap`. These registered decoder results cover RGB24 QTRLE; container I/O, startup and other pixel formats are outside the interval.
