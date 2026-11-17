# Bayer demosaicing

One Surface demosaicer serves BGGR, RGGB, GBRG and GRBG, each in 8-bit,
16-bit little-endian and 16-bit big-endian storage. The red sample's
position in the 2×2 mosaic determines the three channels. Interior pixels
interpolate axial or diagonal neighbors. Boundary tiles reuse their two
primary samples and average green where it is missing. The checked slice
walker also reproduces the final reversed row pair for odd heights.

The public scaler can produce RGB24, native-endian RGB48 or YUV420P directly,
or use the result as input to another scale or format conversion. Surface
preserves the original RGB-to-YUV byte order and applies the context's Q15
color coefficients. When packed source and destination share storage, it
preserves the observable order of the channel assignments.

The output bridge writes only live pixels and addresses each plane using
its declared byte pitch. FFmpeg 8.1.1's template writes a complete final
tile on odd widths, its YUV wrapper advances both chroma planes by U's
pitch, and its RGB48 row-pair code truncates odd pitches to whole words.
The checked path supports tightly packed odd widths and independent pitches.

Run the [combined build](../../upstream/media_build.py) and compare its
libraries with

```sh
python3 ports/ffmpeg/swscale/bayer/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The test compares all 36 direct format pairs through `sws_scale` and
`sws_scale_frame`, with whole frames, top-down and bottom-up slices, both
input byte orders and signed row layouts. It compares visible bytes to stock
using independent source and destination buffers, and checks that the
candidate preserves all output padding. The oracle uses even, matching U/V
pitches where the upstream implementation requires them. Separate public
calls exercise shared buffers, a following resize and protected output
pages at the odd RGB24 row end and the end of the V plane.
