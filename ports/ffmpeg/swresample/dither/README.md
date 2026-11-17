# libswresample dither

The checked implementation covers the three noise distributions and the seven
noise-shaping methods exposed by FFmpeg 8.1.1. FFmpeg's public conversion path
calls these routines when its input or internal precision exceeds the output
precision and dithering is enabled.

- [Noise generation](noise.vive) advances FFmpeg's 32-bit random generator.
  Rectangular noise takes one draw per sample, triangular noise takes two, and
  the high-pass method filters three successive triangular samples.
- [Initialization](init.vive) derives the noise and quantization scales from
  sample formats, output precision and configured gain. Each shaping method
  selects the first matching rate within five percent. The
  [coefficient bank](filters.vive) retains all 15 original sets in binary64
  so initialization can narrow them under the calling thread's rounding mode.
- [Noise shaping](shape.vive) keeps a separate error ring per channel. The
  filter subtracts four-tap groups before applying the platform's integer
  rounding, stores the new error twice to avoid splitting the next dot product,
  and returns the cursor for the next block. A plane can be processed in place.

The [FFmpeg integration](ffmpeg.patch) maps format and buffer descriptors,
retains the AV allocator's error behavior, and publishes the checked
results in its existing context. [Surface arithmetic](ambient.vive) uses
Core’s ambient floating instructions for exponential evaluation, current-mode
rounding and four-tap expressions. The [native conversion](../../../../core/std/native/float_to_int.vive)
preserves the host’s integer result and floating exceptions at extreme gains.

## Compare with upstream

Supply the pinned source tree and a matching configured build containing
static libavutil and libswresample. Build the Vive `nativeC` target first.

```sh
python3 ports/ffmpeg/swresample/dither/check.py \
  --source /path/to/ffmpeg-8.1.1 --stock /path/to/stock-build \
  --out /tmp/vive-ffmpeg-dither
```

The driver compares stock and Surface initialization, complete seeded noise
planes, untouched output bytes, persistent error histories, and chained
in-place and separate-plane calls. It exercises all four standard rounding
modes, rate boundaries, fallback warnings' selected method, and allocation
refusal. A second comparison uses the public `swr_convert` API to exercise
input, output backpressure, cached samples and drain.
