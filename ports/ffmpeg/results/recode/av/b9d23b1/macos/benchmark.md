# Two-stream Matroska recoding on Apple M5 Max

The checked command took **4.5% more wall time** than stock FFmpeg on the 320×192 input and **2.3% more** at 640×360. It used 2.6% and 1.0% less child CPU time on those inputs. The nine-picture clip’s wall-time interval includes equal time and its results depend on which program launched first.

| Input / pictures | Stock wall (ms) | Vive wall (ms) | Paired Vive/stock wall, 95% CI | Stock child CPU (ms) | Vive child CPU (ms) | Paired Vive/stock CPU, 95% CI |
|---|---:|---:|---|---:|---:|---|
| 48×32 / 9 | 12.556 | 14.172 | 1.082 [0.996, 1.145] | 4.526 | 3.910 | 0.873 [0.856, 0.927] |
| 320×192 / 96 | 52.839 | 54.916 | 1.045 [1.026, 1.073] | 71.244 | 69.436 | 0.974 [0.960, 0.977] |
| 640×360 / 72 | 123.502 | 128.554 | 1.023 [1.009, 1.068] | 185.551 | 184.503 | 0.990 [0.983, 0.996] |

The two programs agreed on every video and audio packet, clock and decoded sample, but the Vive release omitted the Matroska Segment Duration field on stdout. Stock FFprobe could report the duration of those stock streams without seeking. It returned no format duration for the Vive streams. These timings describe that exact release. [Original header bytes, stock debug messages and FFprobe output](bench-container-duration.json)

## Inputs and output checks

The inputs reuse the single-stream benchmark’s authored, textured YUV420P pictures and verified compressed MPEG-4 tracks. The fixture adds mono S16LE at 48 kHz through a separate WAV input. Sample `i` is `(i * 7919 + i // 17) % 65536 - 32768`. Stock muxed these tracks without altering any original video packet. Both measured commands selected the first video and first audio and wrote video first in the output. [Fixture generation](../../bench.py)

| Input | Frame rate | Input Matroska (bytes) | PCM samples | Input audio index / start | Output MPEG-4 / PCM packets | Track ending |
|---|---:|---:|---:|---|---:|---|
| 48×32 | 24 | 48,963 | 18,000 | 1 / 0 ms | 9 / 5 | Both at 375 ms |
| 320×192 | 24000/1001 | 4,746,093 | 144,017 | 0 / 73 ms | 96 / 36 | Audio first |
| 640×360 | 25 | 12,548,483 | 159,991 | 1 / 0 ms | 72 / 40 | Video first |

Before timing, both the public and diagnostic Vive programs matched stock on the interleaved packet sequence with filled and unfilled clocks, per-packet payloads, stream and codec fields, and display order. The three outputs contained **17,510,727 MPEG-4 packet bytes**, **644,016 PCM bytes**, and decoded to **33,751,296 YUV bytes**. An independent stock encode of the video-only source reproduced every compressed video packet and every decoded pixel. The PCM from each source and output matched the original samples. The diagnostic compared all 258 pre-mux tuples by stream and observed every queued picture and PCM packet. [Complete media and clock observations](bench-qualification.json)

A forced failure on the third packet write returned `-22` for the same packet handle that was refused. On each of these inputs the file retained the first two PCM packets, exactly 16,384 bytes. The decoder joined and all ten tracked handles were released. Separate controls changed byte 60 of one PCM packet with all clocks intact and shifted the first audio PTS by 11 ms with both elementary streams intact. The data and clock checks distinguished the two changes.

## Container duration

| Input | Stock stdout (s) | Vive stdout (s) | Stock named file (s) | Vive named file (s) |
|---|---:|---|---:|---:|
| 48×32 | 0.375 | absent | 0.375 | 0.375 |
| 320×192 | 4.003 | absent | 4.004 | 4.004 |
| 640×360 | 3.333 | absent | 3.333 | 3.333 |

Each original Vive stdout capture was 11 bytes smaller than stock. The pinned stock muxer logged that it used duration metadata supplied before it wrote the header. The Matroska Info element contained a 2-byte ID `0x4489`, a 1-byte size and an 8-byte float. The Vive stdout captures lacked that element. With named seekable files both programs wrote the final duration during trailer handling. The per-stream packet timestamps and pixel/sample comparisons in the preceding section hold on the actual stdout transport that was timed. [Header comparison and replay](bench-duration.py)

## Sampling

Each fresh process read a Matroska file, decoded and re-encoded progressive 8-bit MPEG-4 video with B pictures, copied the PCM packets, and muxed both streams to nonseekable stdout redirected to the null device. Both commands specified one input and one output video codec thread. The clock covered process creation through exit, including demux, both workers, encoding, copying, muxing and draining. Child CPU sums user and system time across the subprocess’s threads.

| Input | Wall ratio IQR | Wall ratio, stock first | Wall ratio, Vive first | Vive wall below stock |
|---|---|---:|---:|---:|
| 48×32 | [0.973, 1.211] | 0.975 | 1.180 | 9/24 |
| 320×192 | [1.025, 1.075] | 1.034 | 1.056 | 4/24 |
| 640×360 | [1.006, 1.069] | 1.058 | 1.011 | 4/24 |

The 12 warmups and 144 measured children ran from 18:18:30.484 to 18:18:40.642 UTC on October 26, 2026. All exited zero. macOS 26.7.1 chose CPU placement on the 18-logical-CPU M5 Max. Two warmups per arm/input preceded 24 measured pairs per input, 12 per launch order. The seed was 20261026. Each ratio is the median of 24 within-block Vive/stock ratios. Percentile confidence intervals use 10,000 block resamples within the two orders, with seed 20261027. All observations were retained, including the 160.928 ms large stock run in block 23 and the 160.768 ms large Vive run in block 22. [Every measured process, elapsed and CPU time, UTC interval and exit status](bench.tsv) · [Warmup rows, actual commands, host, source pins and statistics](bench.json)

## Reproduce

The public and diagnostic clients used application/runtime `b9d23b1eea1487a30895d9713829ff247cdb302d` and Core compiler `07ba3363cd5da14675a82a273c0977d19c17fa09`. The paired FFmpeg build used upstream 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, hybrid callbacks from `0316e1041591dc4266f245edd2f4c2fdbb62d839` and the image2 close patch at `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. Build both Vive clients with `--parallel-recode`, adding `--recode-test-hooks` for the diagnostic. [Two-stream application instructions](../../../../../recode/av/README.md) · [FFmpeg library builds](../../../../io/image2/macos-build.json)

From the repository root, prepare the base videos and run the exact release into new output paths:

```sh
STOCK=.research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock/ffmpeg
REV=b9d23b1eea1487a30895d9713829ff247cdb302d
BIN=.research-cache/ffmpeg/releases/$REV
FIXTURES=.research-cache/ffmpeg/recode-bench/regenerated-fixtures
OUT=.research-cache/ffmpeg/av-m5-replay
python3 ports/ffmpeg/results/recode/bench.py --stock "$STOCK" --fixtures "$FIXTURES" --prepare
python3 ports/ffmpeg/results/recode/av/bench.py --stock "$STOCK" \
  --vive "$BIN/public/vive-ffmpeg" --hooks "$BIN/diagnostic/vive-ffmpeg" \
  --app-source "$BIN/ports/ffmpeg" --fixtures "$FIXTURES" --work "$OUT" \
  --revision "$REV" --compiler-revision 07ba3363cd5da14675a82a273c0977d19c17fa09 \
  --library-revision 0316e1041591dc4266f245edd2f4c2fdbb62d839 \
  --library-patch-revision ebfb94e4ede324d0a9fa570ef467f38efadcd393 \
  --gate "$OUT/bench-qualification.json" --measure "$OUT/bench.json"
```

Omit `--measure` to run only the media, pre-mux and refusal checks.
