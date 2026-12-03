# AVFrame format planning

FFmpeg's public `sws_scale_frame` derives a format from each input and output
field. Surface normalizes the color metadata, infers missing primaries and
transfer functions, and decides whether a pair can share pixels. It uses the
mastering-display gamut and computes HDR10+ luminance from MaxSCL or the
percentile distribution.

When FFmpeg enables its operation graph, Surface builds the pixel read and
write programs, including bit packing, channel permutation, shifts and byte
order. It builds the exact rational transforms for RGB, YUV and YCgCo,
selects the dither and constructs its matrix. The [graph](../graph/README.md)
compiles and runs the resulting operations. The adapter in `format.c` reads
FFmpeg structures, looks up its luma and transfer tables, and passes checked
results to the native operation-list and allocation APIs.

The `swscale-format` package enables these entry points in the registered
library. [Build the pair](../../upstream/media.md#build-and-compare) and keep
`OUT` set to the build's output directory. From the Vive root run the comparison.

```sh
PYTHONPATH=ports/ffmpeg python3 -m swscale.format.check \
    --stock "$OUT/stock" --vive "$OUT/vive" \
    --link "$OUT/link"
```

The clients compare public frame output, metadata, returned errors, source
component facts, operation order, exact rational coefficients and every
dither entry. They exercise scalar and native CPU selection, odd geometry,
signed input strides, allocated and borrowed planes, and reused contexts.
Two builds configured with `--disable-unstable` exercise the stable frame
APIs separately. The public fixture uses padded rows for packed bitstreams
because stock 8.1.1 can overwrite a neighboring worker's row at short pitches.

The original format implementation is by Niklas Haas and is licensed under
[LGPL-2.1-or-later](../../upstream/licenses/COPYING.LGPLv2.1).
