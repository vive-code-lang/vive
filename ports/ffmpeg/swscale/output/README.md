# Scaler output

FFmpeg hands its output writer a group of vertically filtered source rows.
The `swscale-output` package implements those writers in Surface and installs
them in the pinned libswscale 8.1.1 callback table. The same writers serve
`sws_scale` and `sws_scale_frame`.

| Source | What it writes |
| --- | --- |
| [Shared vertical filter](../vertical.vive), [plane writers](planes.vive) | Integer, left-aligned and floating planes, including interleaved U/V. The [registered scaler](../registered/vertical.vive) shares the integer filter and storage arithmetic. |
| [Packed YUV](packed_yuv) | Packed luma, chroma and alpha, grayscale with alpha, and monochrome error diffusion. |
| [Packed RGB](packed_rgb) | Packed RGB from lookup tables or a color matrix, with the destination's quantization and dithering. |
| [High-depth RGB](high_rgb) | Packed 48- and 64-bit RGB and planar GBR(A), including binary32. |
| [PowerPC rows](power) | AltiVec and VSX signed and unsigned intermediate values, packed YUV phases, and aligned loads and stores. |
| [x86 row conventions](x86) | The quantization and padding of native x86 planar, semiplanar and packed YUYV rows. |

FFmpeg retains the source row pointer tables, color coefficients, lookup
tables and dither history. The C adapters pass these to the checked workers.
The [row reader](rows.vive) sign-extends each 16- or 32-bit working sample.
The workers choose the taps, combine samples, clip and pack each pixel.

The context can select a writer with observable native rounding or a wider
final store. The checked dispatch uses the callback FFmpeg originally selected
to preserve AArch64 and x86 row behavior, 32-bit Arm NEON plane writes and
PowerPC plane and packed writers, and LoongArch LSX/LASX packed RGB.
FFmpeg still switches to exact-width writers for the last two output rows.
For each scaling call the output window records the visible rows and the
gaps between them. An AVFrame buffer can also lend padding past the last
physical row. A caller supplying raw pointers alone gets a bounded edge store,
including when a negative stride places the first logical row at the end of
the allocation.

## Compare against stock

Build the stock and Vive variants with the [registered media
build](../../upstream/media_build.py), then run from the repository root:

```sh
for suite in output output/packed_yuv output/packed_rgb output/high_rgb; do
    python3 "ports/ffmpeg/swscale/$suite/check.py" \
        --stock "$build/stock" --vive "$build/vive" --link "$build/link" || exit
done
```

On x86 or PowerPC, run `output/x86/check.py` or `output/power/check.py` from
`ports/ffmpeg/swscale` with the same arguments to exercise individual CPU masks. The private probes compare raw
rows, padding and dither state. The public probes compare return values,
visible pixels and complete destination allocations, including reversed
strides, sliced input, reused scaler contexts and four-thread frame scaling.
The tight-row comparison runs the same image with and without a borrowed
AVFrame, comparing stock's backed bytes and checking both raw edge guards.

When FFmpeg is built on x86 with inline MMX but without an external assembler,
pinned stock can give its ordinary C plane writer the native MMX filter table.
That table contains row pointers, so the output can vary between processes for
identical input. For a reference build with this configuration, apply the
[filter selection fix](filter-layout.patch) to stock. It keeps ordinary weights
when the x86 initializer installs no MMX plane writer. The checked output
always consumes ordinary weights.

LoongArch's packed RGB control recompiles the two affected native writers using
the [chroma and alpha fixes](packed_rgb/loong-reference.patch). The stock LSX
and LASX single-tap plane callbacks can also read before a row when its width
is smaller than one vector. The [short-row fix](loongarch/short-row.patch)
handles those widths with exact scalar reads and writes. Both repairs leave
the checked Surface path independent of the native row implementation.
