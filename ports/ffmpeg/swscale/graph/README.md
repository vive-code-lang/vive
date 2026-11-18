# Frame conversion graphs

FFmpeg builds a graph for the public `sws_scale_frame` API. With
`--enable-libvive-swscale-graph`, Surface plans its passes, reuses the
graph while frame properties and scaler options match, and applies new
per-frame HDR metadata. A no-op with an empty destination can share the
input. A supplied destination receives the logical planes and any padding
that both buffers actually own.

The same scheduler runs whole images, sliced conversions and interlaced
fields. It builds the resampler's context and per-thread state, and binds
color conversion and LUT stages through FFmpeg's typed interfaces. For
a legacy kernel that may read or store a whole vector, the scheduler
checks the row pitch and the extent of each AVBufferRef. It caches an
aligned image when a vector could leave the allocation or overwrite a
neighboring row or plane. Allocation errors reach the caller, and the
same context can retry.

With `SWS_UNSTABLE`, same-size conversions without chroma subsampling can
compile an operation list. The optimizer tracks per-channel values and
liveness, composes affine transforms and channel permutations, and removes
redundant operations. Backend selection matches those facts with plane
layouts, block sizes and CPU features. The checked copy and scalar
backends handle integer and floating-point pixels, bit and nibble packing,
dither and color matrices. The x86 backend retains the selected SSE/AVX
lane widths, saturating conversions and floating-point evaluation order.
Its packed byte shuffles and ordinary pixel programs execute in Surface.

FFmpeg supplies AVFrame and AVBufferRef lifetimes, the slice-thread
implementation and its logging ABI. The format and color management
providers cover the operations at either side of this graph.
[Pixel and color plans](../format/) · [Color management and 3D LUTs](../color_lut/)

## Qualification

Build the pinned FFmpeg twice, once stock and once with the provider.
Run the same public client against each independent process.

```sh
python3 ports/ffmpeg/swscale/graph/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The test compares status, frame metadata, buffer sharing, visible pixels
and access outside the destination. It exercises fresh and reused
contexts, interlaced fields, packed and planar images, signed strides
and allocation-failure retries. Protected pages put the last visible
byte at the end of real storage. Additional cases lend raw pointers
without AVBufferRefs and interleave independent planes in one buffer.

There are a few places where FFmpeg 8.1.1 itself cannot serve as the
direct oracle for a tight frame.

- Its no-op copy can pass a negative pitch as a byte count or drop the
  last subsampled row of an odd slice. The test uses a positive-pitch
  view of the same logical image and libavutil's plane copy.
- Its native x86 chain enters an empty rectangle. A short vector store
  in the legacy scaler can also cross into another worker's row. The
  test gives stock padded storage and compares its pixels against a
  tightly bounded destination.
- Adding or removing alpha from high-bit-depth planar RGB passes a pixel
  count to a byte copy. The reference copies the three complete color
  planes and gets alpha from stock.

With the experimental framework built, the suite also compares complete
operation programs and the optimizer's output, including accepted and
refused operations, coefficients, channel ranges and plane order. The
stable-only build runs the public-frame and protected-window cases.
The upstream graph and operation backends are by Niklas Haas and are
licensed under LGPL-2.1-or-later.
