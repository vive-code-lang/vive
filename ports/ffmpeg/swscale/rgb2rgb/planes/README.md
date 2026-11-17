# Chroma byte planes

The `swscale-rgb-planes` provider installs three FFmpeg operations. Byte interleave and deinterleave convert between separate chroma planes and packed UV or VU. The YUV410 converter also doubles each chroma plane in both axes.

Disjoint byte planes use the shared strided-copy operation. When an output overlaps an input or another output, each store can change a later read. The ordered worker packs the inputs for one native group before writing its outputs. It reproduces C's alternating loads and stores, x86 and LASX groups of 16, NEON's 16/8/4/1 tails and RISC-V's actual vector length. Splitting overlapping outputs gives both channels offsets into the same writable bytes. The temporary holds at most one group. [Byte lanes](lanes.vive) · [Native span projection](split_view.h)

The interpolator reads each sample at the point where FFmpeg uses it. It preserves the different rounding and access order of the MMX vector prefix and scalar tail. An AVFrame can supply a backed right neighbor for the last vector. A raw plane supplies its visible row and the gaps between rows. [2× interpolation](upsample.vive)

With two configured builds, run the public-frame, installed-row and protected-page comparisons together.

```sh
python3 ports/ffmpeg/swscale/rgb2rgb/planes/check.py \
  --stock STOCK_BUILD --vive VIVE_BUILD --link VIVE_LINK
```
