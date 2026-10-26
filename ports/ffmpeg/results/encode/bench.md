# Streaming native MPEG-4 encoding

All three commands read deterministic progressive YUV420P from YUV4MPEG2, configure FFmpeg’s native MPEG-4 Part 2 encoder for up to two B pictures between reference pictures, a 12-frame GOP, quantizer 3 and one encoder thread, then write streaming Matroska. The Vive program drives frame submission, packets, retry and final drain through the checked scheduler. The encoder and muxer run native FFmpeg code. The stock arm uses FFmpeg's ordinary CLI. The clock covers process launch, video input, encoder setup and native compression, the buffered send/receive loop, muxing and close. FFmpeg performs the compression in all three arms. Its cost is included in these complete command timings.

## Retained-input release (`fc09155`)

The checked scheduler took **0.988–1.015×** the repaired C scheduler’s paired median time on the three workloads. The middle half of the paired observations spanned 1.0 in all three cases. Against stock FFmpeg's full program, the checked command took **1.021–1.040×** as long. Vive and C differ in the scheduler. The stock command also uses a different application and media I/O path.

| Input | Vive ms | Repaired C ms | Stock ms | Paired Vive/C [P25, P75] | Paired Vive/stock [P25, P75] |
| --- | ---: | ---: | ---: | ---: | ---: |
| 48×32, 9 frames | 14.770 | 13.696 | 14.172 | 1.015 [0.955, 1.127] | 1.021 [0.924, 1.121] |
| 320×192, 96 frames | 56.961 | 56.637 | 55.509 | 1.014 [0.988, 1.024] | 1.040 [1.009, 1.061] |
| 640×360, 72 frames | 130.284 | 130.934 | 127.031 | 0.988 [0.971, 1.015] | 1.037 [0.999, 1.064] |

All 216 processes completed on the first run. The checker recorded the same arm and workload order as the numbered-image cohort, with each permutation appearing four times per workload. The coordinated interval on Apple M5 Max, including warmup, ran from 14:44:29.560 to 14:44:44.892 UTC on 2026-10-26 under macOS 26.7.1. The OS selected CPU placement. Each paired ratio is the median of 24 within-block time ratios and can differ from dividing the two elapsed-time medians. [Raw process observations](bench-runs/fc09155/bench.tsv) · [Versions, packet timelines, native object comparisons, and quartiles](bench-runs/fc09155/bench.json)

In the current build, stock and hybrid have byte-identical native MPEG-4 encoder, shared video encoder and motion estimation objects. The hybrid includes the image2 demuxer input-close patch. Stock uses the original pinned FFmpeg source. The measured command opens a YUV4MPEG2 file and writes Matroska. [Paired FFmpeg build](../io/image2/macos-build.json) · [Image2 patch](../../upstream/img2dec-local-close.patch)

## Numbered-image release (`0b7c703`)

On Apple M5 Max the checked command took **0.995–1.012×** the repaired C command's paired median time across three clips. The middle half of the paired observations spanned 1.0 in all three cases. Compared with stock FFmpeg's full CLI, the checked medians were 1.030–1.033×. Vive and repaired C share the host and FFmpeg libraries and differ in the scheduler. Stock also changes the application and its media I/O path.

| Input | Vive ms | Repaired C ms | Stock ms | Paired Vive/C [P25, P75] | Paired Vive/stock [P25, P75] |
| --- | ---: | ---: | ---: | ---: | ---: |
| 48×32, 9 frames | 13.991 | 14.325 | 13.016 | 1.009 [0.875, 1.144] | 1.030 [0.968, 1.213] |
| 320×192, 96 frames | 57.223 | 56.678 | 55.340 | 1.012 [0.992, 1.052] | 1.030 [0.999, 1.063] |
| 640×360, 72 frames | 128.464 | 129.102 | 125.101 | 0.995 [0.977, 1.019] | 1.033 [0.998, 1.044] |

Every workload used each of the six possible arm orders four times. A preflight stopped on a tuple/list difference in the harness's stored fixture description before timing began. After that correction, all 216 timed processes succeeded and every observation was retained. The coordinated macOS 26.7.1 arm64 interval, including warmup, ran from 14:06:01.432 to 14:06:16.934 UTC on 2026-10-26, with CPU placement left to the macOS scheduler. [Raw observations in run order](bench-runs/0b7c703/bench.tsv) · [Commands, toolchains, packet clocks and quartiles](bench-runs/0b7c703/bench.json)

## Output comparisons

| Input | Rate | Frames | Stock I/P/B | Decoded YUV bytes | MPEG-4 packet bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| 48×32 | 24/1 | 9 | 1 / 3 / 5 | 20,736 | 12,095 |
| 320×192 | 24000/1001 | 96 | 9 / 24 / 63 | 8,847,360 | 4,455,975 |
| 640×360 | 25/1 | 72 | 7 / 18 / 47 | 24,883,200 | 12,226,649 |

Each clip moves a deterministic texture across separate Y, U and V planes with square pixels. All use `C420jpeg` and the default limited range. Both timed builds (`0316e104` and `427195f` Core) therefore bypassed the full-range maps in every workload. The tables measure the complete commands on those compilers. The ordinary map loops introduced in `fc13a806` have no throughput measurement here. [Full-range correctness results](range/README.md)

Stock's decoder establishes the byte reference for the lossy output. The harness compares complete codec extradata and every packet payload, packet sizes and flags, stream metadata, display timestamps, picture types and all decoded YUV bytes. It checks PTS/DTS/duration both with FFprobe's ordinary inference and with `+nofillin`. Matroska can omit DTS values that the ordinary view reconstructs. Every input has out-of-order packet PTS, and display timestamps track the rational source cadence to within one container tick.

All three applications matched 16,694,719 MPEG-4 packet bytes, codec extradata, packet clocks and all 33,751,296 decoded YUV bytes in 177 frames. They select Matroska explicitly and use nonseekable stdout. Qualification captures that stream for inspection. Timed processes write the same stream to `/dev/null`, through `pipe:1` in stock and `-` in the two scheduler applications. Each capture had equal byte size across arms and differed in its header beginning at byte 220. A second stock invocation exhibits the same type of variation. The short file's differences are segment and track identifiers, a tag referencing the track, and their CRCs.

The independent C scheduler was first frozen at `a01d94d`. Its initial public build passed the regular inputs, but the bad-frame-marker case emitted two packets where five previously accepted frames had to drain. The separately committed repair flushes those frames before returning the input error. Checked Vive and repaired C passed the chosen application’s ordinary and ASan/UBSan oracle with zero differing fields. All eight public/diagnostic/instrumented variants also passed the 150 file-alias cases in the retained-input release (147 on the numbered-image release). The initial C submission was excluded from timing. [Initial C source](../../authoring/encode/first.c) · [Independent C grade](../../authoring/encode/results.json)

## Reproduction

The selected public source is `fc09155c15ee972453a04eae1f4735a66183d631`, Core compiler `0316e1041591dc4266f245edd2f4c2fdbb62d839`, builtin FFmpeg library release `0316e1041591dc4266f245edd2f4c2fdbb62d839`, FFmpeg 8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The admitted C repair is `affb3ac5df12f142aa0d9e1bdb7d46fcb9be5699`. The paired checked executable matches the canonical public image byte-for-byte. In this pair, all 43 compiler argument vectors matched, as did the 41 other generated C files, 41 shared objects and one archive. The differing object contains the scheduler. [Paired builder](../../authoring/encode/build_control.py) · [Independent grader](../../authoring/encode/grade.py) · [Repaired C source](../../authoring/encode/repaired.c)

With the two matched public applications built, run these commands from the repository root.

```bash
APP_REV=fc09155c15ee972453a04eae1f4735a66183d631
C_REV=affb3ac5df12f142aa0d9e1bdb7d46fcb9be5699
PAIR=.research-cache/ffmpeg/releases/$APP_REV/c-control-repaired/public
RUN=ports/ffmpeg/results/encode/bench.py
ARGS=(--vive "$PAIR/vive/vive-ffmpeg" --c "$PAIR/c/vive-ffmpeg" --revision "$APP_REV"
      --c-revision "$C_REV" --c-source ports/ffmpeg/authoring/encode/repaired.c
      --library-report ports/ffmpeg/results/io/image2/macos-build.json)
python3 "$RUN" "${ARGS[@]}" --prepare-fixtures
python3 "$RUN" "${ARGS[@]}" --measure /tmp/encode-bench.json
```

The runner repeats media admission before timing. For each workload it warms all three executables once, then runs 24 blocks of three fresh processes. Each of the six permutations occurs four times. Input order is shuffled inside each block using the saved seed. The wall clock runs from process creation through exit. Each ratio uses wall times within the same workload and block.

For the numbered-image cohort, use app revision `0b7c70311617878a987bd61dd192677b0ff06bc1`, compiler revision `427195f274dcc7b2f121a2bc3d3dd77001e2cf7d` and library revision `fc65c01c0218edebe81aa1181edcd720a85448f2`. Set `--stock` and `--library` to the corresponding `vive-media-reverse-builtin/stock/ffmpeg` and `vive-media-reverse-builtin/vive` builds, and omit the newer image2 build report. The 24-block schedule and limited-range fixture bytes are the same in both receipts.
