# Horizontal flip performance

This comparison times the hand-written RGB and planar loops at `abffd1d`. The later five-arm comparison also times a reverse-map declaration whose historical compiler generated the element loop in C. [Five implementation controls, two hosts and whole-command replay](optimization/)

On the M5 Max, the checked filter took the same whole-process time as the independent C filter on the single-frame input, about 6% more on the two longer RGB24 inputs, and within 4% on the reordered YUV420P inputs. The isolated row functions differed more. Checked RGB24 reversal took 1.25–1.37× C’s time and one-byte planar reversal took 2.56–3.45× C’s time. The tables show paired elapsed-time ratios, where a ratio above one means Vive took longer.

## Public commands

The C-row arm replaces only the row function in the checked public executable. Both arms call the same checked decoder driver and link the same 36 common objects, G.711 library and FFmpeg archives. The unfiltered arm is the Vive executable on the same input without `-vf hflip`. Stock runs FFmpeg’s ordinary filter graph, rawvideo encoder and muxer, and uses its native QTRLE decoder. All arms use one decoder thread. Stock also uses one filter and output encoder thread.

| Input | Frames | Checked ms | C row ms | Stock ms | Unfiltered Vive ms | Paired Vive/C [P25, P75] | Paired Vive/stock |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| QTRLE RGB24, 32×24 | 1 | 10.425 | 10.504 | 11.076 | 10.359 | 1.000 [0.950, 1.025] | 0.947 |
| QTRLE RGB24, 384×216 | 96 | 14.161 | 13.525 | 13.342 | 11.197 | 1.055 [1.016, 1.146] | 1.073 |
| QTRLE RGB24, 383×215 | 96 | 14.071 | 13.817 | 13.411 | 11.534 | 1.060 [0.984, 1.178] | 1.066 |
| MPEG-4 YUV420P, 320×192 | 72 | 14.107 | 14.621 | 15.208 | 14.980 | 0.966 [0.876, 1.062] | 0.964 |
| MPEG-4 YUV420P, 319×191 | 72 | 14.966 | 14.863 | 15.027 | 14.637 | 0.989 [0.955, 1.050] | 0.983 |

Times are medians of 24 fresh processes. Each workload ran all 24 arm orders once, with the workload order shuffled each block. Every arm read the same warmed file, wrote all decoded bytes to `/dev/null` and completed successfully. The clock covers process creation through exit, so the short input includes startup, probing, decoding and one filtered frame. [480 observations in run order](bench-process.tsv) · [Program sizes, complete quartiles, versions and commands](bench.json)

## Production row objects

These measurements call the same object linked into each public command. A single process allocates two guarded buffers, initializes and checks them, then times alternating calls whose output supplies the next input. The interval covers row calls, their status/count checks and buffer exchange. The driver checks the final pixels and guards after the interval. Each shape has 12 pairs with six runs in either order, and each observation writes approximately 8 MiB in total.

| Row | Pixels | Checked ns/call | C ns/call | Paired Vive/C [P25, P75] |
| --- | ---: | ---: | ---: | ---: |
| RGB24 | 32 | 14.002 | 10.265 | 1.372 [1.329, 1.390] |
| RGB24 | 383 | 140.959 | 107.877 | 1.248 [1.237, 1.301] |
| RGB24 | 384 | 142.151 | 107.472 | 1.321 [1.245, 1.328] |
| Planar | 160 | 12.703 | 4.978 | 2.562 [2.437, 2.708] |
| Planar | 319 | 23.958 | 8.328 | 2.895 [2.748, 2.920] |
| Planar | 320 | 22.145 | 6.428 | 3.445 [3.396, 3.513] |

Apple Clang 21.0.0 emits a 64-byte NEON reversal loop for the C planar path. The checked object uses an eight-byte load, scalar `rev`, store and residual bounds branches per group, followed by a byte tail. Its RGB loop also retains per-pixel bounds branches. These code differences are visible in the linked arm64 objects. No stock row timing was taken. [144 row observations](bench-row.tsv) · [Direct driver](bench_row.c)

## Admission and source size

All three filtered commands matched an independent reflection of each complete decoded stream, totaling 60,839,784 bytes per arm. Stock decoding also matched the original RGB pixels on all three QTRLE inputs. Both 96-frame files have eight key packets, 61 partial deltas and 27 retained pictures. Both MPEG-4 files contain 47 B pictures, 25 packets with different PTS and DTS, and two pictures output after the last packet. The 319×191 YUV420P file includes two 160×96 chroma planes. The separate qualification also exercises negative stride with padded RGB rows, an independently authored odd chroma fixture, row failures and filter-free regressions. [Qualification](README.md)

The independent C author reported receiving the public ABI and behavior without reading the checked row or tests. The frozen first submission built and passed with zero repairs. In both ordinary and ASan/UBSan runs it passed 874 direct reversals and 1,754 unchanged-output refusals. Its public command matched all 20 output checks, nine real rejection cases and three injected row failures, including the checked release's recorded lifetimes. [First grade and release comparisons](bench-first-grade.json)

| Full row source, including comments | Lines | Bytes | o200k_base tokens | cl100k_base tokens |
| --- | ---: | ---: | ---: | ---: |
| Checked Vive | 47 | 1,202 | 348 | 350 |
| Independent C11 | 42 | 1,433 | 408 | 408 |

The token difference measures these two source files. Both arms use the same host and decoded-frame custody code. The direct Mach-O objects are 1,184 and 1,032 bytes, and the complete checked and C executables are 17,322,008 and 17,321,976 bytes. [Measured Vive row](https://github.com/vive-code-lang/vive/blob/abffd1d6fa7d217657169c0d8a30acccc1e43e0b/ports/ffmpeg/hflip.vive) · [Frozen C row](../../../authoring/hflip/first.c)

## Reproduction

The checked app is `abffd1d6fa7d217657169c0d8a30acccc1e43e0b`. The C row is `a6641913c825a7ade4c8180b6729bba1cdb4bcd6`. Both app arms link the builtin hybrid FFmpeg library release `3859745a7f5d4e7df23629f502516a61c447a75a`; stock is independently built from the matching FFmpeg 8.1.1 source `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Use the release compiler and public client builds under `.research-cache/ffmpeg/releases/<revision>` and the builtin FFmpeg pair at `.research-cache/ffmpeg/vive-media-windows-builtin`. [Builtin build instructions](../../../upstream/media.md)

From the repository root, with the checked release built, run:

```sh
CONTROL_BUILD=/tmp/vive-hflip-control
C_FIRST=ports/ffmpeg/authoring/hflip/first.c
RUN=ports/ffmpeg/authoring/transcode/hflip_bench.py
python3 ports/ffmpeg/results/transcode/hflip/bench_control.py --source "$C_FIRST" --out "$CONTROL_BUILD/public"
python3 "$RUN" --prepare --c "$CONTROL_BUILD/public/vive-ffmpeg"
python3 "$RUN" --c "$CONTROL_BUILD/public/vive-ffmpeg" --c-row "$CONTROL_BUILD/public/hflip_row.o" \
  --c-source "$C_FIRST" --c-revision a6641913c825a7ade4c8180b6729bba1cdb4bcd6 --measure /tmp/bench.json
```

The process interval including warmup was 12:21:28.495–12:21:35.466 UTC, and the direct-row cohort ran 12:21:35.466–12:21:36.425 UTC on 2026-10-26. Both ran in a coordinated timing interval on macOS 26.7.1 arm64, with CPU placement controlled by the macOS scheduler. [Harness](../../../authoring/transcode/hflip_bench.py) · [Row-control relinker](bench_control.py)
