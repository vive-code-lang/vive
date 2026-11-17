# Scaled VVC inter prediction

Reference-picture resampling filters a block at fractional luma or chroma
coordinates. [The Surface worker](prediction.vive) applies the phase-selected
horizontal convolution, narrows each result to the codec's signed 16-bit
intermediate and applies the vertical convolution. The output can be signed
prediction samples, clipped pixels, or weighted and clipped pixels. A ring of
four or eight horizontally filtered rows fits every supported block in 2 KiB.
The adapter supplies the source halo, signed strides and native sample order.
The decoder supplies the phase filter banks and fixed-point coordinates.

The FFmpeg 8.1.1 native control backports two upstream fixes. The weighted
callback used the output offset as the block height and omitted the weight
denominator from the rounding shift. [Callback argument order](https://github.com/FFmpeg/FFmpeg/commit/707d77fd2817948c7b30934d1de7f3eb4c2d7906)
and [weighted RPR shift](https://github.com/FFmpeg/FFmpeg/commit/7ce1d0a1b9344046543a8ed8fc53cb262b55db71).

Run `python3 ports/ffmpeg/h26x/vvc_scaled_filters/check.py STOCK CORRECTED_NATIVE
CHECKED SAMPLES`. The test compares every registered depth, plane, width and output
mode with a direct two-dimensional convolution over the original filter banks.
A test-only FFmpeg records the callbacks reached by real streams. The decoder
checks use the pinned FFmpeg FATE corpus and the [upstream weighted RPR
reference](https://github.com/FFmpeg/FFmpeg/commit/5477ef7206fed815c91672c5b5a1b1952186853b).
