# QuickTime Animation decoder results

The all-depth decoder matched stock FFmpeg 8.1.1 across 424 frames from seven upstream FATE movies, including the full palettes for indexed images and alpha for ARGB. The registered API also exercised all eleven accepted coded-depth values, both stride directions and recovery after a refused packet. [All-depth qualification](depths.json) · [Decoder and reproduction commands](../../upstream/qtrle.md)

## RGB24 experiments

The checked decoder and stock FFmpeg 8.1.1 produced identical RGB pixels on two genuine inter-frame MOVs and the official 24-bit sample, `aletrek-rle.mov`. Both public FATE targets passed on stock and hybrid. With an earlier valid output held, the checked decoder rejected a truncated delta before writing pixels; the next duplicate reused the last valid backing and the next valid delta used its contents. Stock published a partially changed image for the same malformed input. [Registration, buffer ownership and reproduction](../../upstream/qtrle.md) · [Functional evidence](functional.json)

The current implementation fills eight repeated RGB pixels with three packed stores. On repeat-only keys, its registered decoder took 0.33–0.58× stock time on Apple M5 Max and 0.59–0.79× on Xeon. Literal and mixed traces also improved over the original Vive loops on both hosts. Released sparse deltas at 640×360 took 1.028× the original time on M5. [Selected implementation, paired raw observations and two rejected alternatives](opt/)

## Original registered decoder timing

Values are median microseconds per `avcodec_send_packet`/`avcodec_receive_frame` call pair, stock then Vive. Each ratio is the median of twelve paired Vive/stock times. “Held” means a caller kept the previous output alive through the next decode. “Released” means it dropped the output immediately. [Elapsed nanoseconds and execution order for all 480 observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/qtrle/timing.json)

| Size | Encoded trace | Released µs, stock / Vive | Paired ratio | Held µs, stock / Vive | Paired ratio |
| --- | --- | ---: | ---: | ---: | ---: |
| 160×90 | literal-key | 23.57 / 5.65 | 0.238× | 25.05 / 7.02 | 0.281× |
| 160×90 | repeat-key | 4.15 / 5.75 | 1.371× | 4.65 / 5.97 | 1.291× |
| 160×90 | delta | 0.16 / 0.17 | 1.061× | 0.73 / 0.76 | 1.011× |
| 160×90 | duplicate | 0.19 / 0.21 | 1.008× | 0.25 / 0.18 | 0.943× |
| 160×90 | mixed | 7.48 / 2.96 | 0.394× | 9.41 / 4.55 | 0.476× |
| 640×360 | literal-key | 536.54 / 187.83 | 0.356× | 400.00 / 111.21 | 0.278× |
| 640×360 | repeat-key | 70.42 / 91.04 | 1.293× | 95.67 / 108.17 | 1.162× |
| 640×360 | delta | 0.17 / 0.17 | 1.056× | 27.87 / 35.45 | 1.165× |
| 640×360 | duplicate | 0.13 / 0.14 | 1.030× | 0.14 / 0.14 | 1.021× |
| 640×360 | mixed | 88.77 / 23.54 | 0.265× | 98.23 / 35.81 | 0.355× |

Literal-only keys and the mixed key/delta/duplicate trace were faster in Vive at both sizes. Repeat-only keys took 1.16–1.37× stock time. At 640×360, a sparse delta with the previous output released took about 0.17 µs in either decoder. Holding that output required FFmpeg to obtain another writable backing and preserve the untouched rows. The medians were 27.87 µs for stock and 35.45 µs for Vive; the paired ratio’s interquartile range was 0.950–1.442. Duplicates reuse the existing frame and stayed near parity. The 160×90 duplicate ratios had broad interquartile ranges of 0.823–1.432 (released) and 0.680–1.534 (held).

Each stock-encoded corpus contains either only literal key pixels, only repeated key pixels, a cycle of six deltas restoring the initial image, duplicate packets, or a 13-frame mix. Each six-delta cycle writes 48 literal pixels and 96 repeated pixels; the rest of those six images comes from the retained state. Both decoders and both ownership policies emitted the exact source RGB bytes across two consecutive cycles of every corpus: 496 frames and 182,131,200 byte comparisons in total. [Per-trace geometry, packet lengths, operation counts and qualification receipts](qualified-traces.json)

The Apple M5 Max run used stock FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Apple Clang 21.0.0. Both decoder libraries used `-O3`, one decoder thread, and the normal ARMv8/NEON configuration. The compiled stock `qtrle_decode_24bpp` body uses AArch64 integer loads and stores, including the upstream two-pixel literal path; this build has no separate codec-specific NEON implementation. The builds use the same FFmpeg refcount and copy-on-write machinery.

Packet reads, context creation, priming keys, and a warm trace precede the timing interval. The timed loop includes a three-pixel result sum and frame release/retention. The raw data contains 153,024 decoder calls totaling 0.457196 seconds in stock and 0.269230 seconds in Vive. Per-profile loop counts differ, so these totals do not represent a natural workload mix. Only the registered decoder path was timed; MOV I/O, the encoder and full application startup are outside the interval.

## Reproduce

Build the matched stock and hybrid binaries first. Preparation encodes the traces, compiles the C driver and verifies complete RGB output without recording time. The second command runs the paired measurements. Use a quiet host.

```sh
python3 ports/ffmpeg/upstream/qtrle_build.py
python3 ports/ffmpeg/qtrle_timing.py prepare --report /tmp/qtrle-qualified.json
python3 ports/ffmpeg/qtrle_timing.py time --rounds 12 --cpu-label 'Apple M5 Max' --report /tmp/qtrle-timing.json
```

[Trace generator and runner](../../qtrle_timing.py) · [Registered libavcodec timing loop](../../upstream/qtrle_timing.c)
