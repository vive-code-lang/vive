# FFmpeg scaling

The combined FFmpeg build uses Surface through libswscale's public APIs.
The registered workers handle pixel layouts, filter rows and output planes.
Each provider includes its pinned FFmpeg patch and a public comparison against
an independently linked stock library. The [registered scaling guide](registered/README.md)
explains how to replay the comparisons and which CPU-specific routines still run.
The standalone converters below expose smaller image and geometry APIs directly
to Vive callers.

## Replay

For a same-size pixel conversion, build the standalone worker and compare it to the stock FFmpeg command. Start at the Vive root with the [Core toolchain and FFmpeg build prerequisites](../upstream/README.md#prepare-the-source-and-compiler). The reference builder fetches the pinned FFmpeg archive into its cache and prints the path to the executable.

```sh
./dev build nativeC
WORK=$(mktemp -d)
python3 ports/ffmpeg/reference.py --cache "$WORK"
python3 ports/ffmpeg/swscale/check.py --native-c core/.lake/build/bin/nativeC \
  --stock "$WORK/build/ffmpeg" --report "$WORK/packed.json"
```

Expect the checker to report 255 of 255 matching frames under default CPU dispatch and 40 conversions matching the scalar outputs. The report records the first differing byte if a frame differs. For a direct AVFrame comparison with allocation guards, use the same stock **build directory** and a C compiler with AddressSanitizer and UndefinedBehaviorSanitizer runtimes.

```sh
python3 ports/ffmpeg/swscale/bench.py --native-c core/.lake/build/bin/nativeC \
  --stock-build "$WORK/build" --verify-only --sanitize --report "$WORK/safety.json"
```

This checks 34 outputs and collects zero timed samples. The [geometry](geometry.md), [nearest-neighbor](nearest.md) and [planar](planar.md) checks exercise other standalone APIs.

## Find the registered operation

Use the [paired media build](../upstream/media.md#build-and-compare) for `sws_scale` and `sws_scale_frame`. The [registered check](registered/README.md) compares complete outputs against the independently linked stock library. Start at the stage that first differs.

| Symptom | Where to look |
| --- | --- |
| The wrong path runs for a frame | [Formats and metadata](format/README.md), [format setup](format_setup/README.md), [context](context/README.md), [startup](startup/README.md), [conversion graph](graph/README.md), [Vulkan](graph_vulkan/README.md) |
| A slice is misplaced or a row is missing | [Legacy slice API](legacy/README.md), [row scheduling](schedule/README.md), [row storage](slices/README.md), [row descriptors](row_descriptors/README.md), [cascaded stages](cascade/README.md) |
| A scaled edge or chroma position differs | [Sampling grid](grid/README.md), [filter construction](filter_plan/README.md), [filter setup](filter_setup/README.md), [vectors](vectors/README.md), [fast bilinear](fast_bilinear/README.md), [grayscale filtering](gray-horizontal/README.md) |
| Colors, alpha or packed bytes differ | [Layout](layout/README.md), [input](input/README.md), [output](output/README.md), [color matrix](color_matrix/README.md), [lookup tables](color_lut/README.md), [gamma](gamma/README.md), [alpha](alpha/README.md), [Bayer](bayer/README.md), [palette](palette/README.md), [palette and XYZ tables](pixel_tables/README.md), [half precision](half_tables/README.md) |
| A direct conversion depends on CPU dispatch | [RGB dispatch](rgb_dispatch/README.md), [byte shuffles](rgb_shuffle/README.md), [chroma planes](rgb2rgb/planes/README.md), [BGR to YUV](rgb_yuv_callbacks/README.md), [YUV to RGB](yuv_rgb_callbacks/README.md), [ARM32](arm32/README.md) |

## Standalone packed pixel conversion

The checked image converter supports 17 same-size conversions between RGBA and
`monow`, `monob`, `gray`, `gray16be`, `rgb24`, `rgb48be`, `rgba`, `ya8`
and `ya16be`. It implements FFmpeg 8.1.1's default treatment of untagged
packed pixels. The profile accepts positive forward row strides and full
frames. The separate geometry and planar exports handle packed resizing and
planar YUV/RGB conversion with matrix, range, chroma-siting and signed-plane
memory layout. [Packed ABI](image.h) · [Geometry](geometry.md) · [Planar conversion](planar.md)

`vive_sws_row_bytes` returns the active row length. `vive_sws_image` requires
disjoint source and destination buffers and checks both complete extents before
writing. On success, `written` is the offset just past the last active pixel,
including inter-row strides and excluding trailing padding. On invalid sizes,
formats or overlap it leaves the output and scalar unchanged. The caller
supplies live storage of the indicated sizes. [Image loop](image.vive)

RGB24 conversion processes four pixels per iteration with unaligned-safe,
checked packed reads and writes. Its one-to-three-pixel tail uses the ordinary
fixed-width map. Big-endian RGB48 conversion passes through stock's
limited-range BT.601 intermediate in both directions. Gray and YA have
different luma and alpha rounding rules. Monochrome output preserves the
stock dither phase. The scalar scaler uses neutral luma beyond the right
edge. FFmpeg's x86 horizontal scaler repeats the last pixel to finish each
four-lane group, then uses neutral luma for the remaining bits. The checked
converter reads only the active pixels in either mode. A caller using an
explicit FFmpeg CPU policy can pass its horizontal lane count to
`vive_sws_image_lanes`. External row padding remains untouched.
[Four-pixel loop](block.vive) · [Packed maps](packed.vive) · [Fixed-point matrix](matrix.vive)

## Pixel comparison

The checker compares all 255 raw frames to FFmpeg's default CPU dispatch in
tight and padded layouts. It also compares the 20 partial-width monochrome
frames to FFmpeg with `-cpuflags 0` using the one-lane checked path. Both
comparisons include the unused bits in the last active byte and check that
stride padding remains untouched. For the 1×1 RGBA to `monow` case, the
original x86 scaler produces `0xf5` and the scalar scaler produces `0xd5`.

In the linked historical run, the pinned FFmpeg CLI supplied 255 independent
rawvideo frame outputs across all 17 directions. The 510 conversions matched
all 3,850,374 active
oracle bytes (1,206,541 pixels), both tightly packed and with odd address
offsets and row padding. Widths include every tail length for the four-pixel
loop, and wide input channels independently traverse all 65,536 codes in a
256×256 image. Eleven invalid calls preserved both output and scalar sentinel.
The separately linked AVFrame caller and generated Vive C passed 34 cases
with AddressSanitizer and UndefinedBehaviorSanitizer. Its pinned libswscale
binary was built normally. [Pixel results](parity.json) · [Sanitizer results](safety.json)

## Conversion time

The [packed conversion measurements](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/swscale/README.md#conversion-time) report 12 paired time ratios per direction and size on an Apple M5 Max. The timed calls use preallocated frames on one thread. The [geometry timing study](geometry-timing.md) measures the resizing API separately. [Raw packed timings](timing.tsv) · [Summary](timing.json)

## Earlier sources

The [earlier cohorts and replay commands](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/swscale/README.md#earlier-sources) compare the per-pixel dispatch, per-format map and four-pixel RGB loop. Use the source and compiler pins in that record when reproducing it. [Packed map implementation](packed-ir/README.md)
