# VVC inter prediction

[motion.vive](motion.vive) implements the motion-compensation stage between VVC block prediction and pixel interpolation. The registered decoder calls three Surface procedures to generate an intermediate prediction, write a single-reference block, or combine two references.

For each reference, Surface computes integer and fractional sample positions, selects the luma or chroma coefficients, and requests the source region with the tap halo. Scaled pictures reuse the decoder's [RPR coordinate calculation](../vvc_resampling/) and [scaled interpolation callbacks](../vvc_scaled_filters/). Surface selects the weighted, BCW, optical-flow, or average result from slice, coding-unit, and motion state. [The C adapter](vvc_mc_adapter.h) maps FFmpeg fields, scratch planes, and typed DSP callbacks to those requests.

Build and compare against an existing stock FFmpeg 8.1.1 build:

```sh
python3 build.py vive --archive /path/to/ffmpeg.tar.gz --out /tmp/vvc-mc
python3 check.py /path/to/stock /tmp/vvc-mc/link/libvive_vvc_mc.a
```

The direct check runs upstream's eight prediction entry points and the checked decoder adapters over the same source planes, weights, motion vectors, and pixel callbacks. It compares every output byte including canaries. Both use the maintained [native weighted-scaled pixel correction](../vvc_scaled_filters/native-weighted-scaled.patch), since the original callback reads its offset argument as an output height.
