# libswresample

`--enable-libvive-swr` keeps FFmpeg’s public ABI and runs the audio pipeline through checked Surface. The FFmpeg `aresample` filter and the public `swr_convert()` and `swr_convert_frame()` calls use the same implementation. The stream controller selects the internal sample format and orders conversion, channel mixing, rate conversion, and dithering. It retains unconsumed input across calls and handles compensation, delay, and draining. [Stream controller](stream/) · [Public frame API](frame/)

Each processing stage owns a separate part of the public behavior.

| Stage | What runs in Surface |
| --- | --- |
| [Sample conversion](convert/) | Converts the six sample formats, handles packed and planar channels, maps or silences channels, and preserves the order of overlapping reads and writes. |
| [Channel mixing](rematrix/) | Builds default and custom channel matrices, normalizes coefficients, and mixes each active output row. |
| [Filter bank](bank/) | Builds and normalizes cubic, Blackman–Nuttall and Kaiser phases. Exact rate ratios determine the initial phase count and the bank needed for compensation. |
| [Rate conversion](engine/) | Plans how many frames fit, samples every channel from the same initial phase, then commits consumption and the new fractional position. |
| [Dither](dither/) | Generates the noise sequence, selects the shaping filter, and updates each channel’s feedback history. |
| [Optional libsoxr adapter](soxr/) | Chooses the external engine’s settings, handles its buffered input and EOF, and reports delay. The optional libsoxr library performs the resampling when selected. |

The integer FIR filters implement Q15 and Q30 convolution with signed rounding, saturation, and optional interpolation. The floating filters implement binary32 and binary64 reductions. The point sampler uses a Q32 increment to copy raw 16-, 32-, or 64-bit samples. Its rational clock determines consumption independently so a rounded increment cannot accumulate time drift. [Integer FIR](integer.vive) · [Floating FIR](float.vive) · [Point sampling](point.vive) · [Phase and window checks](clock.vive)

The adapter gives every channel the same starting clock and publishes the returned state after all planes succeed. Each checked kernel validates the complete read and write windows before its first sample write. Under aggressive one-tap downsampling, the rational cursor can land beyond the current source block even though every sample read is in bounds. The adapter returns FFmpeg’s public `EINVAL` before advancing a pointer. A checked view refusal returns `AVERROR_EXTERNAL` and the CLI discards the failed output frame. Earlier planes may have filled temporary storage. No checked sample kernel allocates.

FFmpeg supplies its public C structs, option and layout APIs, buffer allocation, and CPU capability information. Platform math functions and the optional libsoxr dependency retain their normal library ABIs. A native CPU reduction can use a different floating-point order from the portable DSP. The dispatcher fixture compares raw sample bits and floating exception flags against the implementation installed by the stock FFmpeg build. [Dispatch oracle](layout_tests/) · [Build and patch order](build.py)

## Historical integer and point measurements

These results cover the earlier integer FIR and point implementation on arm64 macOS, at FFmpeg 8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Core `fc5d5d5307b5efda65744ae73528238c06740a34`. [Sample and API results](results.json) · [Upstream FATE results](fate.json)

- All 156 configured upstream S16P, S32P and nearest-float FATE targets passed on both stock and production. Five instrumented upstream targets also recorded actual common FIR, interpolated FIR and point calls. Their WAV inputs come from FFmpeg’s own `audiogen` tool.
- Fifteen CLI profiles produced identical PCM and packet timestamps across stock, production and observed builds using a seekable WAV file and stdin. They cover mono, stereo and six channels, U8/16-bit inputs, internal 16-/32-bit integers, 32-/64-bit point payloads, exact/coarse phase banks, and three filter shapes. The results contain 522,315 channel samples and 86 packets per transport. Independent rational states matched all 388 common FIR, 72 interpolated FIR and 112 point calls across file and pipe. A four-tap 2× cubic filter matched the independent integer formula on all 49,472 interior channel samples, including the centered impulse.
- Both public API layout directions returned 7,535 stereo FIR frames and 8,926 point frames from 8,193 input frames, after seven samples of compensation over 109 output samples. Stock and checked outputs, 181 FIR and 201 point call results, delays and next PTS matched, including flush and 30 zero-output-capacity holds per run. Forced upstream allocation failure preserved both output planes and the same context succeeded on retry. Three one-tap overshoot cases preserved stock’s public error, delay and clock through later blocks and flush.
- Independently generated banks covered 512 S16 and 512 S32 cases, totaling 12,821 matched samples in both endian modes. Another 384 point windows matched 77,037 raw sample selections against the Q32 selector and rational clock. ASan/UBSan exercised truncated and overlapping views, excessive cursor advances and zero capacity with all Vive allocator hooks set to abort.
- The test-only interposer shortened a real second stereo plane by one byte. The checked FIR transcode stopped at call 10 after the first 30,040 bytes of a matching 45,464-byte stream. The point transcode stopped at call 8 after 49,152 of 98,968 bytes. Both returned exit code 187. [Interposer](trace.c) · [Public API fixture](api_check.c)

## Reproduce

Run from the repository root. `CORE` should point to the `core/` directory of the chosen checkout, with `lake build nativeC` completed there. The test reads the release archive and writes source trees, binaries and per-case evidence under `WORK`. It requires Python 3.12+, Make, Clang, and FFmpeg’s normal build tools.

```sh
FFREV=239f2c733de417201d7ad3b3b8b0d9b63285b2b1
CORE=/absolute/path/to/checked-out/core
REV=$(git -C "$CORE" rev-parse HEAD)
WORK="$PWD/.research-cache/ffmpeg/swresample-registered"
ARCHIVE="$PWD/.research-cache/ffmpeg/n8.1.1.tar.gz"
mkdir -p "$(dirname "$ARCHIVE")"
test -f "$ARCHIVE" || curl -fL "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/$FFREV" -o "$ARCHIVE"
for mode in stock vive observed; do
  python3 ports/ffmpeg/swresample/build.py "$mode" --out "$WORK" --archive "$ARCHIVE" \
    --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" -j 4
done
python3 ports/ffmpeg/swresample/check.py --build "$WORK" --compiler-revision "$REV" \
  --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" --results "$WORK/results.json"
python3 ports/ffmpeg/swresample/fate.py --build "$WORK" -j 4 --results "$WORK/fate.json"
python3 ports/ffmpeg/swresample/stream/check.py --stock "$WORK/stock" --vive "$WORK/vive" \
  --source "$WORK/src-stock" --link "$WORK/link-vive"
python3 ports/ffmpeg/swresample/layout_tests/check.py "$WORK/stock" "$WORK/layout-tests" \
  --native "$CORE/.lake/build/bin/nativeC"
python3 ports/ffmpeg/swresample/bank/check.py --stock "$WORK/stock" --surface "$WORK/vive" \
  --source "$WORK/src-stock" --archive "$WORK/link-vive/libvive_swr.a"
```

The [converter](convert/check.py), [matrix](rematrix/check.py), [dither](dither/check.py), [AVFrame](frame/check.py), and [libsoxr](soxr/check.py) fixtures exercise each stage directly. The libsoxr check uses a stock build configured with the optional library.

## Provenance

The integer accumulators, point selection and phase semantics are ported from FFmpeg’s `resample_template.c` and `resample.c`, copyright © 2004–2012 Michael Niedermayer. The Vive port and FFmpeg patch context retain LGPL-2.1-or-later. The configure integration requires `--enable-version3` when linking the checked runtime. [Upstream fixed-point kernel](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswresample/resample_template.c) · [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3) · [Vive licensing](../../../docs/licensing.md)

The build and check commands share `$WORK`: keep the stock and Vive configurations together there so the API comparison links against the intended pair. The FATE runner is separate from the direct API and kernel checks.
