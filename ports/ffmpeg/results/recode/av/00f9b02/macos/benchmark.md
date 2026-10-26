# Two-stream recoding with Matroska duration on Apple M5 Max

The corrected Vive release wrote the same Segment Duration as stock on every input. Both programs produced the same MPEG-4 and PCM packets, decoded video and audio, and packet clocks. Vive took **5.5% more wall time** than stock at 320×192. The 48×32 and 640×360 wall-time intervals include equal time.

| Input / pictures | Stock wall (ms) | Vive wall (ms) | Paired Vive/stock wall, 95% CI | Stock child CPU (ms) | Vive child CPU (ms) | Paired Vive/stock CPU, 95% CI |
|---|---:|---:|---|---:|---:|---|
| 48×32 / 9 | 13.379 | 14.092 | 1.026 [0.959, 1.113] | 5.518 | 4.870 | 0.886 [0.863, 0.908] |
| 320×192 / 96 | 54.638 | 57.737 | 1.055 [1.029, 1.086] | 76.069 | 73.126 | 0.973 [0.960, 0.995] |
| 640×360 / 72 | 129.403 | 133.615 | 1.029 [0.996, 1.051] | 193.621 | 191.487 | 0.9819 [0.9730, 0.9997] |

The two arms ran the same complete command. They opened a Matroska input, decoded progressive YUV420P MPEG-4, encoded it with two B pictures, copied mono S16LE at 48 kHz, and wrote Matroska to nonseekable stdout redirected to the null device. Both used one video codec thread before and after the input. Each wall-time observation includes process creation through exit. Child CPU sums user and system time for the subprocess across its threads. [144 measured processes](bench.tsv) · [Commands, warmups, host and statistics](bench.json)

## Actual output qualification

The run opened the same three Matroska input files retained from the original cohort. It reused their video and audio tracks without regenerating or remuxing them. The short clip’s tracks end together at 375 ms. For the medium clip the audio is input track zero, starts 73 ms late and ends first. For the large clip the video ends first. Output stream zero is video in all three.

| Input (bytes) | Output video / audio packets | PCM samples | Stdout duration, ticks | Named-file duration, ticks | Stdout Matroska (bytes) |
|---:|---:|---:|---:|---:|---:|
| 48,963 | 9 / 5 | 18,000 | 375 | 375 | 50,353 |
| 4,746,093 | 96 / 36 | 144,017 | 4,003 | 4,004 | 4,853,219 |
| 12,548,483 | 72 / 40 | 159,991 | 3,333 | 3,333 | 13,257,906 |

Before timing, the stock, public Vive and diagnostic streams were captured from the actual stdout command into regular files. Their Matroska I/O remained nonseekable. On each capture an independent parser located Segment Info’s `0x4489` element and compared its 11 physical bytes. FFprobe also reported the corresponding format duration. Named-file runs checked the seekable behavior separately. The medium clip illustrates the difference between duration metadata written before encoding and the final length a seekable writer can patch at the trailer. All three programs produced the same duration bytes and the same total file size on each transport. Segment and track IDs can vary across separately muxed files. [Original header bytes and FFprobe records](bench-container-duration.json)

The qualification compared interleaved packets with both default and unfilled timestamps, packet extents and bytes, stream attributes and codec extradata, display order and picture types. The video-only control produced the same **17,510,727 compressed MPEG-4 bytes** and **33,751,296 decoded YUV bytes**. The independently authored audio supplied **644,016 PCM bytes**. The diagnostics matched stock on every one of the 258 pre-mux tuples, including stream index, PTS, DTS, duration and bytes. On each forced third-write refusal, the same rejected packet shell returned `-22`; exactly the first two PCM packets reopened, and all ten tracked handles were released. Named-file controls also reopened and compared packet bytes, video and audio. These checks finished before the timer began. Timed children wrote stdout directly to the null device. [Media, clocks and refusal records](bench-qualification.json)

## Samples and scope

Two warmups per arm and input preceded 24 paired blocks per input, split evenly between stock-first and Vive-first. Warmup times were recorded separately and excluded from the estimates. The warmup order, input order within blocks and arm order came from seed 20261026. All 156 children exited zero. No observation was excluded. The first medium Vive process took 84.130 ms, and the largest stock and Vive observations were 150.588 and 152.714 ms on the large input.

| Input | Wall ratio IQR | Wall ratio, stock first | Wall ratio, Vive first | Vive wall below stock |
|---|---|---:|---:|---:|
| 48×32 | [0.947, 1.175] | 0.978 | 1.078 | 10/24 |
| 320×192 | [1.019, 1.104] | 1.072 | 1.040 | 2/24 |
| 640×360 | [0.994, 1.054] | 1.031 | 1.025 | 8/24 |

Arm times are medians of 24 processes. Ratios are the median of each arm pair’s Vive/stock ratio. The 95% percentile intervals use 10,000 resamples of whole pairs within the two launch orders, with seed 20261027. The interval with warmups was 18:41:37.499 to 18:41:48.231 UTC on October 26, 2026. macOS 26.7.1 assigned the processes to CPUs on an 18-logical-CPU M5 Max. The one-minute system load averages were 10.206 at the start and 10.000 at the end. The earlier release’s trial ran in a different window (4.182 to 4.215). These complete-command trials do not measure the isolated cost of writing the duration field. [Historical release and its missing field](../../b9d23b1/macos/benchmark.md)

## Reproduce

The application and runtime were `00f9b0215ad8bffc90def27bb54fe9c3012fb82f`, built with Core `07ba3363cd5da14675a82a273c0977d19c17fa09`. The paired FFmpeg 8.1.1 build used upstream `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, hybrid callbacks from `0316e1041591dc4266f245edd2f4c2fdbb62d839` and the image2 close patch at `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. Build the public client with `--parallel-recode` and the diagnostic with that flag plus `--recode-test-hooks`. [Application build](../../../../../recode/av/README.md) · [Paired FFmpeg build](../../../../io/image2/macos-build.json)

The measured run pointed `--retained-inputs` at the unchanged earlier Matroska files. To produce equivalent inputs where those files are unavailable, first run the base fixture generator and then run the stock-only arm into a new input directory. The final command uses the same balanced sampling routine and seed as the original two-stream cohort.

```sh
STOCK=.research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock/ffmpeg
REV=00f9b0215ad8bffc90def27bb54fe9c3012fb82f
BIN=.research-cache/ffmpeg/releases/$REV
FIXTURES=.research-cache/ffmpeg/recode-bench/regenerated-fixtures
INPUTS=.research-cache/ffmpeg/av-m5-replay-inputs
OUT=.research-cache/ffmpeg/av-m5-replay-00f9b02
python3 ports/ffmpeg/results/recode/bench.py --stock "$STOCK" --fixtures "$FIXTURES" --prepare
python3 ports/ffmpeg/results/recode/av/bench.py --stock "$STOCK" --fixtures "$FIXTURES" \
  --work "$INPUTS" --gate "$INPUTS/stock.json"
python3 ports/ffmpeg/results/recode/av/bench.py --stock "$STOCK" --fixtures "$FIXTURES" \
  --retained-inputs "$INPUTS" --work "$OUT" --vive "$BIN/public/vive-ffmpeg" \
  --hooks "$BIN/diagnostic/vive-ffmpeg" --app-source "$BIN/ports/ffmpeg" \
  --revision "$REV" --compiler-revision 07ba3363cd5da14675a82a273c0977d19c17fa09 \
  --library-revision 0316e1041591dc4266f245edd2f4c2fdbb62d839 \
  --library-patch-revision ebfb94e4ede324d0a9fa570ef467f38efadcd393 \
  --gate "$OUT/bench-qualification.json" --duration-report "$OUT/bench-container-duration.json" \
  --measure "$OUT/bench.json"
```

Omitting `--measure` runs the entire media and container gate without collecting timing samples. [Benchmark runner](../../bench.py)
