# Chroma sampling and fixed-point steps

The public scaler negotiates a source and destination grid before it constructs
filter coefficients. [Chroma negotiation](chroma.vive) chooses the horizontal
resolution from the image widths, pixel readers and writers, requested dither
and full-chroma flags. It applies the vertical drop count and rounds plane sizes
up so the last row or column of an odd image has a sample.

[Phase planning](phase.vive) computes all four 16.16 increments, including
FFmpeg's fast-bilinear endpoint convention when its legacy x86 workers are
available. The FFmpeg adapter supplies pixel descriptors, native capabilities
and diagnostics. Surface publishes negotiated flags and dithering as it makes
each decision, so callers observe the same state from log callbacks.

After building stock and Vive FFmpeg, compare the live fields, admission and
diagnostics through `sws_init_context`:

```sh
python3 ports/ffmpeg/swscale/grid/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The probe enumerates every advertised source and destination pixel format,
along with odd and even grids, custom horizontal filtering, ordered and
error-diffusion dithering, and scaling-ratio limits.

[Sample storage](storage.vive) chooses the working precision, conversion buffer
size and destination stride before the first filter is planned. An unscaled
8-bit to float-gray conversion initializes its 256-entry binary32 table
through the same module. The public test compares every table bit, the chosen
depths and the floating flags in all four rounding modes.
