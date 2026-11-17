# FFmpeg scaling

The combined FFmpeg build uses Surface through libswscale's public APIs.
The registered workers handle pixel layouts, filter rows and output planes.
Each provider includes its pinned FFmpeg patch and a public comparison against
an independently linked stock library. The [registered scaling guide](registered/README.md)
explains how to replay the comparisons and which CPU-specific routines still run.
The standalone converters below expose smaller image and geometry APIs directly
to Vive callers.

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

Each cell gives the median of 12 paired Vive/stock time ratios, followed by
the interquartile range. Values below one mean Vive used less time. Both arms
converted the same aligned, preallocated AVFrames on one thread and matched a
separate stock CLI oracle before and after timing. The timed region includes
the warm public conversion call; file I/O, compilation, allocation and CLI
startup are outside it. The identity comparison uses actual preallocated
destination storage in both arms. [Paired measurements](timing.tsv) · [Results](timing.json)

| Direction | 257×129 | 640×360 | 1920×1080 |
| --- | ---: | ---: | ---: |
| monow → rgba | 1.02 [0.95, 1.24] | 1.11 [0.91, 1.45] | 1.11 [1.04, 1.24] |
| monob → rgba | 0.96 [0.90, 1.02] | 0.98 [0.95, 1.07] | 1.21 [1.07, 1.31] |
| gray → rgba | 4.59 [4.43, 4.90] | 6.00 [5.91, 6.09] | 4.93 [4.68, 5.74] |
| gray16be → rgba | 1.42 [1.41, 1.47] | 1.70 [1.65, 1.72] | 1.62 [1.54, 1.75] |
| rgb24 → rgba | 7.08 [6.72, 7.34] | 4.35 [4.30, 4.36] | 6.93 [5.18, 7.53] |
| rgb48be → rgba | 1.60 [1.54, 1.66] | 1.58 [1.43, 1.66] | 1.69 [1.54, 1.81] |
| rgba → rgba | 25.54 [24.55, 26.64] | 26.39 [24.21, 27.71] | 21.02 [20.55, 21.93] |
| ya8 → rgba | 0.93 [0.91, 0.96] | 1.05 [0.99, 1.14] | 0.88 [0.88, 0.89] |
| ya16be → rgba | 1.09 [1.07, 1.16] | 1.12 [1.08, 1.29] | 1.27 [1.23, 1.30] |
| rgba → monow | 0.60 [0.58, 0.63] | 0.77 [0.72, 0.80] | 0.77 [0.72, 0.78] |
| rgba → monob | 0.63 [0.57, 0.68] | 1.00 [0.97, 1.01] | 0.78 [0.74, 0.81] |
| rgba → gray | 1.61 [1.51, 1.74] | 1.59 [1.55, 1.60] | 1.90 [1.83, 1.94] |
| rgba → gray16be | 1.55 [1.53, 1.61] | 1.50 [1.48, 1.54] | 1.46 [1.39, 1.57] |
| rgba → rgb24 | 3.56 [3.55, 3.59] | 4.36 [4.25, 4.40] | 3.78 [3.68, 4.06] |
| rgba → rgb48be | 1.54 [1.52, 1.56] | 1.74 [1.52, 1.83] | 1.58 [1.56, 1.63] |
| rgba → ya8 | 1.30 [1.23, 1.40] | 1.46 [1.27, 1.58] | 1.28 [1.27, 1.29] |
| rgba → ya16be | 1.06 [1.03, 1.10] | 1.14 [0.98, 1.24] | 1.10 [1.06, 1.14] |

All 51 conditions ran on one shared Apple M5 Max, 18 logical CPUs, macOS
26.7.1 and Apple Clang 21 at `-O3`. The 1-minute host load moved from 10.36
to 10.89. Six blocks ran stock first and six ran Vive first per condition.
The raw TSV records each monotonic elapsed time and iteration count.
At 1080p RGBA→RGBA took 1.410 ns/pixel in Vive and 0.066 ns/pixel in stock.
Results apply to this CPU, build and in-process conversion boundary.

## Earlier sources

These two RGB columns were compared within each block of a separate
three-arm run. Each cell is four-pixel-loop time divided by ordinary
single-pixel-map time. All three arms produced the same active pixels.
Absolute stock ratios in the earlier run can differ from the final cohort.
[Paired RGB measurements](timing-rgb-block.tsv) · [Results](timing-rgb-block.json)

| Direction | 257×129 | 640×360 | 1920×1080 |
| --- | ---: | ---: | ---: |
| rgb24 → rgba | 0.26 [0.25, 0.27] | 0.17 [0.17, 0.18] | 0.21 [0.20, 0.22] |
| rgba → rgb24 | 0.25 [0.25, 0.28] | 0.22 [0.21, 0.22] | 0.30 [0.28, 0.31] |

The first cohort compared a scalar loop that dispatched on format per pixel
with stock. The second compared the original loop, the per-format map source,
and stock within the same blocks. Both earlier cohorts used nine directions
at the same three sizes. The source replay applies the small historical
patches in order. In three-arm TSVs, `generic` identifies the comparison
source and `vive` the candidate. [Initial pairs](timing-initial.tsv) ·
[Initial results](timing-initial.json) · [Map comparison](timing-map.tsv) ·
[Map results](timing-map.json) · [Restore map source](mapped-loop.patch) ·
[Restore initial source](generic-loop.patch)

## Replay

The snapshots use FFmpeg 8.1.1 at
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the Vive compiler at
`fc5d5d5307b5efda65744ae73528238c06740a34`, after the removal of the
library-specific native map emitter. Supply the corresponding installed
paths through `check.py --native-c ... --stock ...` and
`bench.py --native-c ... --stock-build ...`, or use the repository caches.

```sh
python3 ports/ffmpeg/swscale/check.py --report parity.json
python3 ports/ffmpeg/swscale/bench.py --verify-only --sanitize --report safety.json
python3 ports/ffmpeg/swscale/bench.py --all-directions --report timing.json --tsv timing.tsv
python3 ports/ffmpeg/swscale/bench.py --rgb-blocks --report rgb.json --tsv rgb.tsv
python3 ports/ffmpeg/swscale/bench.py --with-control --report maps.json --tsv maps.tsv
python3 ports/ffmpeg/swscale/bench.py --initial-only --report initial.json --tsv initial.tsv
```

For a quick functional comparison of packed conversions, run:

```sh
python3 ports/ffmpeg/swscale/check.py --stock "$STOCK_FFMPEG" --report /tmp/swscale-packed.json
```

Here `$STOCK_FFMPEG` is the reference executable, not its build directory. The geometry and planar guides have separate checks because resizing and color-space conversion exercise different entry points.
