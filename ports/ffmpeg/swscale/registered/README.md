# Surface workers in libswscale

The combined FFmpeg build uses these workers through the public `sws_scale`
and palette APIs. The standalone converters one directory up have their own
frame contracts and tests.

* `planes.vive` copies signed-stride planes, rearranges 8-bit RGB and YUV
  components between packed, planar and semiplanar storage, and expands a
  palette to 24 or 32 bits. Pixel descriptors provide plane, spacing and
  offset. Input and output can use different strides. The palette API also
  handles overlapping input, destination and table storage.
* `horizontal.vive` applies FFmpeg's signed 14-bit coefficients for all four
  portable 8/16-bit input and 15/19-bit intermediate combinations.
* `vertical.vive` filters 8-, 9-, 10-, 12-, 14- and 16-bit integer output
  planes. It handles both a single source line and a weighted set of lines,
  including ordered dither and 16-bit centered accumulation. FFmpeg lends
  the checked inner product each row of its noncontiguous line buffer.

FFmpeg still constructs the filter coefficients, chooses the processing
graph, and supplies the CPU-specific implementations it selects in place of
these portable kernels. Other color transforms and packed output filters
also remain upstream. The FFmpeg routines ported here originate in Michael
Niedermayer's libswscale under LGPL-2.1-or-later.

Build the stock and substituted tools with
[`upstream/media_build.py`](../../upstream/media_build.py). With `$build`
set to its output directory, run the public differential with

```sh
python3 ports/ffmpeg/swscale/registered/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The test links two executables so each can set its FFmpeg CPU policy before
the library initializes. It compares API return values and complete output
allocations, including padding and canaries. Cases include independent
negative strides, bottom-up slices, odd chroma planes, byte order, palette
aliasing, and resizing with point, bilinear, bicubic and Lanczos filters.
