# MPEG-4 decode and re-encode on Apple M5 Max

The checked command took 1.481× stock time for 96 pictures at 320×192 and 1.535× stock time for 72 pictures at 640×360. Every paired observation on those two workloads favored stock. The nine-picture workload changed direction with run order, and its 95% interval included 1.0.

| Input | Pictures | Stock median (ms) | Vive median (ms) | Paired Vive/stock median [P25, P75] | 95% interval |
|---|---:|---:|---:|---:|---:|
| 48×32 | 9 | 15.103 | 15.868 | 1.085 [0.831, 1.210] | [0.982, 1.118] |
| 320×192 | 96 | 55.018 | 80.143 | 1.481 [1.427, 1.521] | [1.439, 1.517] |
| 640×360 | 72 | 127.951 | 196.411 | 1.535 [1.504, 1.559] | [1.522, 1.548] |

Each timed process opened the same compressed Matroska input and ran the complete native MPEG-4 decode, encode and mux command. Both programs requested one decoder thread and one encoder thread. Both wrote nonseekable Matroska to stdout, redirected to the null device. Stock runs its FFmpeg CLI. Vive runs its checked composed scheduler against the registered FFmpeg libraries. The wall times include process startup, file I/O and pipeline scheduling. [Raw process times](bench.tsv) · [Builds, packet clocks and statistics](bench.json)

Each workload ran 24 paired blocks after two untimed runs per arm. Stock ran first in 12 blocks and Vive first in 12. The workload order and arm orders were randomized from a recorded seed. The ratios use paired wall times within each block. The IQR uses inclusive quartiles. The 95% percentile interval uses 10,000 bootstrap resamples of complete pairs within their arm-order groups.

The short clip’s paired median was 0.828 when stock ran first and 1.212 when Vive ran first. The medium clip’s corresponding medians were 1.495 and 1.468. The large clip’s were 1.559 and 1.509. All 144 timed processes succeeded. The one arm observation outside a Tukey 1.5×IQR fence was the 24.770 ms stock run in short block 21. All observations remain in the table. Every paired ratio fell inside its workload’s fences.

The 12 warmups and 144 timed processes ran from 15:22:32.379 to 15:22:45.117 UTC on October 26, 2026, a 12.738-second interval on macOS 26.7.1. The macOS scheduler selected CPU placement.

## Media admission

The three inputs use the [earlier encoder benchmark's texture generator](../../../encode/bench.py), dimensions and rates. The Y4M declaration is `C420mpeg2` so the source Matroska stream and decoded MPEG-4 pictures both specify left-sited chroma. The earlier `C420jpeg` declaration produced a center stream tag and left-sited decoded pictures, which the checked profile refused. Both input-generation arms used the same Y, U and V samples. Comparing the complete source MPEG-4 packet bytes confirmed that the declaration preserved all 12,095, 4,455,975 and 12,226,649 compressed bytes, respectively.

Before timing, the public Vive command and stock matched on every compressed output packet, codec extradata, the stream fields in the receipt, normal and no-fill packet clocks and flags, picture types, and all decoded YUV bytes. A diagnostic Vive build also matched the stock `-debug_ts` trace for each input picture clock, encoder packet and pre-mux submission. None of these probes ran inside a timed observation.

| Input | Decoded input pictures (I/P/B) | Re-encoded pictures (I/P/B) | Output MPEG-4 packet bytes | Output YUV bytes | Input decoder drain PTS (ms) |
|---|---|---|---:|---:|---:|
| 48×32 | 1 / 3 / 5 | 2 / 2 / 5 | 13,606 | 20,736 | 333 |
| 320×192 | 9 / 24 / 63 | 9 / 24 / 63 | 4,561,923 | 8,847,360 | 3962 |
| 640×360 | 7 / 18 / 47 | 7 / 18 / 47 | 12,935,198 | 24,883,200 | 2840 |

The short checked run received encoder packet PTS 5 after sending encoder EOF. Stock received that packet before EOF. They both then emitted PTS 8 and 7. The full packet order, size, clocks and pixels matched. Both larger workloads agreed on the drain lists, PTS 95 and 94 at 320×192, and PTS 71 and 70 at 640×360. [Independent scheduler and stock corpus](../../stock/README.md)

## Reproduce

The public app and runtime are from `a096baad8cf1b459545ac04a481d6772cadd0fe6`. Core compiler `07ba3363cd5da14675a82a273c0977d19c17fa09` produced the checked scheduler. Stock and the linked hybrid use FFmpeg 8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The hybrid callbacks come from `0316e1041591dc4266f245edd2f4c2fdbb62d839` with the image2 input-close patch at `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. The two builds have byte-identical MPEG-4 encoder, decoder, video encoder and motion-estimation objects. [Paired library build](../../../io/image2/macos-build.json) · [Build the public and diagnostic clients](../../../../recode/README.md) · [Benchmark runner](../../bench.py)

With the archived public and diagnostic binaries already built, run from the repository root

```sh
APP=a096baad8cf1b459545ac04a481d6772cadd0fe6
CORE=07ba3363cd5da14675a82a273c0977d19c17fa09
LIB=0316e1041591dc4266f245edd2f4c2fdbb62d839
PATCH=ebfb94e4ede324d0a9fa570ef467f38efadcd393
MEDIA=.research-cache/ffmpeg/vive-media-img2dec-close-builtin
CLIENT=.research-cache/ffmpeg/releases/$APP
RUN=ports/ffmpeg/results/recode/bench.py
python3 "$RUN" --stock "$MEDIA/stock/ffmpeg" --prepare
python3 "$RUN" --stock "$MEDIA/stock/ffmpeg" --library-build "$MEDIA/vive" \
  --vive "$CLIENT/public/vive-ffmpeg" --hooks "$CLIENT/diagnostic/vive-ffmpeg" \
  --revision "$APP" --compiler-revision "$CORE" --library-revision "$LIB" \
  --library-patch-revision "$PATCH" --measure /tmp/recode-bench.json
```

Use `--qualify FILE` in place of `--measure FILE` to replay the media gates alone. Each timed run repeats those gates before warmup.
