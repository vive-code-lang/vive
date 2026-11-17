# Integer timestamp arithmetic

The combined FFmpeg build uses Surface for the integer functions in `libavutil/mathematics.c`. Public callers keep their original `AVRational`, timestamp, rounding and state-pointer API. The adapter expands rational fields into words. Surface supplies GCD, modular difference, rescaling, clock comparison and accumulation. These operations allocate no memory and call no foreign functions.

Surface callers can import `time.vive` directly. Its checked entry points report overflow without publishing partial state. The public FFmpeg entry points select its wrapping integer arithmetic where the historical API admits a result past the signed range. Both use the same rescaling, stable-add and delta calculations.

| Checked function | Result |
| --- | --- |
| `av_rescale_rnd` | Scales a signed timestamp by `b/c`, with all five rounding modes and optional `AV_ROUND_PASS_MINMAX`. |
| `av_rescale_q_rnd` | Converts between two `AVRational` clocks with the same rounding policy. |
| `av_compare_ts` | Returns signed −1, 0 or +1 in the pinned comparison order. |
| `av_add_stable` | Advances a timestamp by a rational increment without accumulating rounding drift. |
| `av_rescale_delta` | Returns an output timestamp and the next sample-clock state. Keep one state per stream and initialize it to `INT64_MIN`. |

Run `python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/time/registered.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-timestamps` against the combined FFmpeg build to compare returned timestamps and mutated sample clocks at the signed boundaries.

The C ABI passes timestamps as two’s-complement words and reads each rational numerator, denominator and rounding enum from its low 32 bits. An invalid rescale, or one whose positive magnitude exceeds `INT64_MAX`, produces FFmpeg’s `INT64_MIN` sentinel. Without the pass flag, FFmpeg first clamps the magnitude of a negative `INT64_MIN` to `INT64_MAX`. The stdlib’s unsigned word product supplies both halves of the multiplication. Rescale adds its rounding bias with carry and divides the two-word numerator without signed intermediate overflow.

Stable addition reproduces FFmpeg’s conversion of `inc` to the signed `int` member of `AVRational`, including continued-fraction reduction to `INT_MAX`. The pinned stable-add binary has an unusual result for a negative integral increment. With both clocks `1/1`, `5 + (−1)` returns `5` and `INT64_MIN + (−1)` returns `INT64_MAX`. The limit calculation in upstream C crosses the signed boundary. Vive spells those observed low-word operations explicitly. A zero divisor for the stable-add remainder refuses.

The checked delta refuses `AV_NOPTS_VALUE` as input, a duration whose low signed 32 bits are negative, or an overflow in a signed intermediate such as `2 * in_ts` on the stateful path. The simple path still accepts extreme timestamps when its own arithmetic fits. Delta writes both scalar outputs together and refuses overlapping output words. FFmpeg declares `av_compare_ts` undefined when a timestamp exceeds the opposing time base’s signed range. Comparisons outside that range in the fixture are release-specific observations.

## Reproduce

Use Python 3.12+, a built Core `nativeC`, a stock FFmpeg 8.1.1 build containing `ffmpeg`, `ffprobe` and `libavutil/libavutil.a`, and its corresponding FFmpeg source tree. From the Vive repository root run the following commands. The probe rebuilds the published Matroska reader from `bbbe3e31717bf8e7e0c6c1416272a22656a6a415` and regenerates its media in the work directory.

```sh
python3 ports/ffmpeg/avutil/time/check.py \
  --native-c "$NATIVE_C" --runtime "$VIVE_RUNTIME" \
  --ffmpeg-source "$FFMPEG_SOURCE" --stock-build "$STOCK_BUILD" \
  --compiler-revision "$VIVE_COMPILER_REVISION" \
  --work .research-cache/ffmpeg/avutil-time/normal --report /tmp/av-time-normal.json

python3 ports/ffmpeg/avutil/time/check.py --sanitize \
  --native-c "$NATIVE_C" --runtime "$VIVE_RUNTIME" \
  --ffmpeg-source "$FFMPEG_SOURCE" --stock-build "$STOCK_BUILD" \
  --compiler-revision "$VIVE_COMPILER_REVISION" \
  --work .research-cache/ffmpeg/avutil-time/sanitized --report /tmp/av-time-sanitized.json
```

For a consumer needing only one entry, export by name. Each generated translation unit contains that entry’s reachable checked procedures.

```sh
"$NATIVE_C" export ports/ffmpeg/avutil/time/time.vive av_rescale_q_rnd vive_av_rescale_q_rnd > av_rescale_q_rnd.c
cc -std=c11 -O2 -I"$VIVE_RUNTIME" -c av_rescale_q_rnd.c
```

The numerical test calls the five original libavutil functions directly. It covers small signed rationals exhaustively, all rounding modes and pass flags, invalid forms, full-width fixed and seeded operands, positive and negative stable increments, discontinuities, repeated delta sequences and atomic refusals. A separate 128-bit test oracle verifies every direct rescale. The checked product and quotient remain unchanged on targets without a native 128-bit type.

Three FFmpeg-generated Matroska files carry MPEG-4 B pictures and 48 kHz signed PCM. Three authored fixtures exercise fractional default durations, missing timestamps and Xiph lacing. For every physical packet the harness compares track, PTS, duration and file position with stock FFprobe with parsing and inferred timing disabled. It then checks clock conversion, comparison, stable addition and per-stream delta state against libavutil. The six files contain 72 packets, 14 backward video PTS transitions and three missing PTS. In the audio-offset fixture the first audio packet starts at tick 73 in a `1/1000` time base. The report covers these five exported routines; production commands that call stock libavutil continue through their existing path. [Observed results](results.json)

The checked adaptations preserve Michael Niedermayer’s upstream copyright and LGPL-2.1-or-later license. [Pinned timestamp implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/mathematics.c) · [Public API](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/mathematics.h) · [Pinned rational reduction](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.c) · [License](../../upstream/licenses/COPYING.LGPLv2.1)

## Further qualification

The original published arithmetic receipt stays at `9f042a44`. A separate test
chains 13,810 stable additions in five sequences and compares every returned
position with both stock and the exact rational clock. It covers 44.1/48 kHz
PCM-to-millisecond clocks, 24000/1001 pictures in a 90 kHz clock, crossing
zero, and an origin above the consecutive-integer range of binary64. The
normal and ASan/UBSan runs agreed. The same supplemental test exercises four
64-bit representations of the C `int` duration, including one refusal with
unchanged outputs. Invoke `check.py --chains` with the same compiler and stock
options as above. [Separate endpoints and duration-word results](chains.json)

`clients.py` exercises a built `vive-ffprobe` against its independent stock
FFprobe using complete selected packet, stream and format fields on regular
files and pipes. The authored media include an unusual sample rate, a long
RF64 declaration with zero physical samples, a long gap between physical
PCM packets, and an origin of 2⁴² ticks at 1,000,003 nanoseconds per tick.

```sh
python3 ports/ffmpeg/avutil/time/clients.py --app "$VIVE_FFPROBE" --stock "$STOCK_BUILD/ffprobe" \
  --work .research-cache/ffmpeg/avutil-time/clients --app-revision "$VIVE_PROBE_REVISION" --report /tmp/av-time-clients.json
```

The independent Linux run covers the original five-function release with a separately identified compiler and stock archive. [Linux inputs and outcomes](linux/README.md)

At `b997a201`, ordinary and ASan/UBSan `vive-ffprobe` builds matched stock for all selected fields in eight file/pipe cases (346 packet rows per build). The long-start file reported `4398059705.243533` for its integer start and `4398059705.299533` for its floating Segment Info duration. The latter follows FFmpeg’s binary64 expression and truncation. [Consumer results](clients.json)
