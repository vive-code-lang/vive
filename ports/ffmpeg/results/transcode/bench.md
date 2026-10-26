# Decoding video to raw frames

The checked Vive executable took 1.071×, 1.045× and 1.033× the wall time of the independent C executable on the three workloads below. Both use the same public command, C host, single-thread decoder setting and hybrid FFmpeg libraries. These are whole-process observations, including startup, FFmpeg decoding and writing every frame. They do not separate time spent in the two driver bodies.

| Input and decoded workload | Vive ms | C ms | Stock FFmpeg ms | Paired Vive/C [P25, P75] | Paired Vive/stock [P25, P75] |
| --- | ---: | ---: | ---: | ---: | ---: |
| QTRLE, 32×24 RGB24, 1 frame | 9.297 | 8.744 | 9.220 | 1.071 [1.002, 1.097] | 0.992 [0.949, 1.124] |
| QTRLE, 384×216 RGB24, 96 frames | 10.154 | 9.975 | 11.806 | 1.045 [1.004, 1.093] | 0.853 [0.795, 0.939] |
| MPEG-4 Part 2, 320×192 YUV420P, 72 frames | 13.390 | 13.091 | 13.149 | 1.033 [0.976, 1.059] | 1.011 [0.949, 1.057] |

Times are medians across 12 blocks. Each ratio is the median of 12 within-block ratios. On the one-frame input startup contributes substantially to the observed ~9 ms. The stock executable runs FFmpeg’s ordinary command-line filter, rawvideo encoder and muxer path. It also uses upstream QTRLE, while both apps link the checked QTRLE callback. MPEG-4 uses the upstream decoder in all three. The stock ratios describe these full commands. [All elapsed quartiles and paired ratios](bench.json) · [All 108 observations in run order](bench.tsv)

## Inputs and acceptance

Pinned FFmpeg encoded all three inputs at 24 fps. Each output was decoded independently by the three executables and compared byte-for-byte. Both QTRLE outputs were also compared against the original generated pixels. The one-frame clip yielded 2,304 bytes. The longer MOV contained eight key packets, 61 partial-line deltas and 27 retained pictures and yielded 23,887,872 bytes. The MPEG-4 stream yielded 6,635,520 bytes. FFprobe found four I, 21 P and 47 B pictures. Twenty-five packets had different PTS and DTS, display timestamps matched sorted packet PTS, and two pictures were emitted after the final packet. FFmpeg's decoded bytes are the reference for this lossy stream.

The C source was frozen before grading at `c80b91a`. The C driver and checked driver use the host at `73f8847` and hybrid static archives from `e0ef85c`. The C executable was admitted after its first build with zero repairs. Both normal app executables contained the registered checked QTRLE entry point, FFmpeg's packet send and MPEG-4 decoder symbols, and the same dynamic library list. Executable sizes were 17,321,784 bytes for Vive, 17,321,816 for C and 21,954,936 for stock. The JSON records the release revisions, exact executable paths, commands, independent stock/hybrid version and configuration banners, and macOS/CPU details. [Frozen independent C](../../authoring/transcode/first.c) · [Checked orchestration](../../transcode/driver.vive) · [Hybrid library build](../../upstream/media.md)

## Running the comparison

With the three qualified executables in the locations recorded in the JSON, run from the repository root:

```sh
python3 ports/ffmpeg/authoring/transcode/bench.py
python3 ports/ffmpeg/authoring/transcode/bench.py --measure --output /tmp/transcode-bench.json
```

The first command writes reproducible fixtures under the ignored research cache and validates their complete output. The second repeats validation, makes one untimed pass per arm and input to warm file and executable pages, then sends decoded frames to `/dev/null` in every measured child. The clock spans process creation through exit. Each workload uses all six arm permutations exactly twice, giving six observations in each pairwise order. Workload order is shuffled within every block with the recorded seed. The M5 Max run used macOS 26.7.1, Apple Clang 21.0.0 and FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The coordinated interval including warmup was 11:46:18.441–11:46:19.709 UTC on 2026-10-26. CPU placement remained under the macOS scheduler.
