# Encoding decoded video frames as QOI

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../../core/runtime/README.md)

The two public commands select the first video stream from a QuickTime file, decode RGB24 and write one complete QOI image per frame using `-c:v qoi -f image2pipe`. The filtered variants also run `-vf hflip`. The Vive command uses the checked video driver, QTRLE decoder and QOI encoder. The plain encoder reads the decoder's RGB plane directly; the flipped encoder reads the packed result of the checked row filter. Stock uses FFmpeg’s ordinary pipeline, native codecs and filter graph.

On Apple M5 Max, the 96-frame checked commands took **0.959–0.995×** stock FFmpeg's time across both dimensions and filter settings. The single-frame commands took about 10–11 ms, including process startup. These ratios compare the complete encoding commands; several of the middle 50% intervals span 1.0.

| Input | Filter | Checked ms | Stock ms | Paired checked/stock [P25, P75] |
| --- | --- | ---: | ---: | ---: |
| 32×24, 1 frame | Plain | 10.268 | 10.586 | 0.934 [0.875, 0.998] |
| 32×24, 1 frame | Hflip | 10.870 | 10.808 | 0.987 [0.916, 1.062] |
| 384×216, 96 frames | Plain | 39.236 | 40.679 | 0.970 [0.891, 1.006] |
| 384×216, 96 frames | Hflip | 39.962 | 40.548 | 0.974 [0.928, 1.019] |
| 383×215, 96 frames | Plain | 37.718 | 39.502 | 0.959 [0.926, 0.990] |
| 383×215, 96 frames | Hflip | 38.105 | 38.901 | 0.995 [0.922, 1.026] |

Times are medians of 24 runs per cell. The last column uses the median of paired within-block ratios, so it can differ from dividing the two time columns. All 288 processes succeeded. The coordinated interval including warmup ran from 13:04:44.679 to 13:04:53.777 UTC on 2026-10-26, under macOS 26.7.1 with Apple Clang 21.0.0 and scheduler-selected CPU placement. [Raw observation order and nanoseconds](bench.tsv) · [Commands, toolchains, packet sizes and quartiles](bench.json)

## Inputs and byte validation

| QTRLE input | Frames | Original RGB bytes | Stock QOI bytes, plain | Stock QOI bytes, flipped |
| --- | ---: | ---: | ---: | ---: |
| 32×24 | 1 | 2,304 | 2,481 | 2,481 |
| 384×216 | 96 | 23,887,872 | 31,623,138 | 29,129,427 |
| 383×215 | 96 | 23,715,360 | 31,351,964 | 28,972,553 |

The two longer MOV files each contain eight key packets, 61 partial-line deltas and 27 retained frames. The harness compares stock QTRLE decoding against the original generated RGB bytes. Across the six outputs, each implementation produced the same 121,082,044 QOI bytes. The independent packet reader recovered all 386 images and matched the 95,211,072 expected RGB bytes against the original or independently reflected rows. It checked headers, opcodes, footers and frame order. Stock FFmpeg's native QOI decoder independently recovered the same RGB bytes from every concatenated stream. [Previously qualified input clips](../hflip/bench.md) · [Independent QOI packet reader](../../../transcode/qoi_check.py)

All input clips have fixed geometry and all stock QOI packets use colorspace flag 0. Horizontal reversal changes the QOI opcode sequence and produced about 8% fewer encoded bytes on the longer clips. The filtered/plain comparison includes both the reversal and the resulting change in encoding and output work. Each fresh process reads a warmed input, encodes every output frame and writes to `/dev/null`. The complete command time includes launch, format detection, decoding, optional filtering, encoding and output. [Benchmark harness](bench.py)

## Reproduction

The public app source is `e8fa3ab15fe8870058a99dba674c7db2ae39c569`. Both FFmpeg builtin library builds use release `fc65c01c0218edebe81aa1181edcd720a85448f2` and upstream FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The checked app links the hybrid libraries and its reverse-map horizontal flip; stock uses its native command-line codecs and filter. [Build the library pair](../../../upstream/media.md) · [Public command profile](../../../transcode/README.md)

With the release builds in the locations recorded by the harness, run from the repository root:

```sh
RUN=ports/ffmpeg/results/transcode/qoi/bench.py
APP=.research-cache/ffmpeg/releases/e8fa3ab15fe8870058a99dba674c7db2ae39c569/public/vive-ffmpeg
python3 "$RUN" --prepare-fixtures --vive "$APP"
python3 "$RUN" --vive "$APP" --measure /tmp/qoi-bench.json
```

The first invocation generates inputs and qualifies all output; on this corpus the checked and stock encoders chose identical packet bytes in every frame. The second compares each complete output to the qualified stream before collecting times. All 24 arm permutations run once per workload. Within each block the workload order is shuffled using the retained seed. Each arm has one untimed warmup per input; decoder, filter and output encoder threads are fixed to one where the native command exposes them. Each paired ratio uses observations from the same block and workload. [Ordinary command qualification](macos-arm64.json) · [ASan/UBSan command qualification](macos-arm64-sanitized.json)
