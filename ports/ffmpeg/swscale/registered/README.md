# Surface workers in libswscale

The combined FFmpeg build uses these workers through the public `sws_scale`
and palette APIs. The standalone converters one directory up have their own
frame contracts and tests.

* `planes.vive` copies signed-stride planes, rearranges 8-bit RGB and YUV
  components between packed, planar and semiplanar storage, and expands a
  palette to 24 or 32 bits. Pixel descriptors provide plane, spacing and
  offset. Input and output can use different strides. The palette API also
  handles overlapping input, destination and table storage.
* `horizontal.vive` applies signed Q14 filter coefficients to 8- or 16-bit
  input and produces 15- or 19-bit intermediates. The portable, ARM NEON,
  x86 SSE/AVX2, PowerPC AltiVec/VSX and LoongArch LSX/LASX callbacks select
  the same checked worker with their native sample representation, narrowing
  and row footprint. The filter stays in row-major order, including the last
  partial AVX2 gather group.
* [Range conversion](../range/range.vive) maps luma and chroma between
  limited and full range. Its checked callbacks preserve the selected
  dispatcher's signed narrowing and final vector width.
* `vertical.vive` filters 8-, 9-, 10-, 12-, 14- and 16-bit integer output
  planes. It handles both a single source line and a weighted set of lines,
  including ordered dither and 16-bit centered accumulation. FFmpeg lends
  the checked inner product each row of its noncontiguous line buffer.

The [filter constructor](../filter_plan/README.md) can supply the canonical
coefficient tables. FFmpeg selects callbacks for the processing graph.
RISC-V uses the portable horizontal and range callbacks. The original kernels
are part of Michael Niedermayer's libswscale under LGPL-2.1-or-later.

Build the stock and substituted tools with
[`upstream/media_build.py`](../../upstream/media_build.py). With `$build`
set to its output directory, run the public differential with

```sh
python3 ports/ffmpeg/swscale/registered/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The row differential can also call the callback selected by each library.
It compares the intermediate values and the next 32 storage slots after the
active row. On x86 it exercises SSE2, SSSE3, SSE4 and both AVX2 gather
policies. PowerPC can select AltiVec separately and LoongArch can select
LSX on a LASX machine. A protected-page test covers the LSX four- and
eight-tap loop. Stock reads eight coefficient rows even when only the one
visible row and its three padding rows exist. Surface uses those four rows.

```sh
python3 ports/ffmpeg/swscale/registered/row_check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The test links two executables so each can set its FFmpeg CPU policy before
the library initializes. It compares API return values and complete output
allocations, including padding and canaries. Cases include independent
negative strides, bottom-up slices, odd chroma planes, byte order, palette
aliasing, and resizing with point, bilinear, bicubic and Lanczos filters.

The pinned release reverses vertically subsampled planes using floor division
when it receives bottom-up slices. For a 34×17 YUV420P identity copy, this
can write 17 bytes before a chroma plane. The native prerequisite keeps the
original coordinates for direct converters on partial chroma rows, and
reverses separable filter input using the physical plane height. The tight
allocation check compares those repaired outputs to unmodified stock receiving
the same slices in forward order. [Fix](bottom-slices.patch) ·
[AddressSanitizer replay](bottom_slices.py)
