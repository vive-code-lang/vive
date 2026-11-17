# Scaling stages

FFmpeg builds a series of scaling contexts when the input and output cannot use
one worker. The [stage planner](plan.vive) chooses the intermediate format,
image dimensions and child filters. A gamma conversion scales RGBA64LE between
two lookup passes. A Bayer image first converts to its native RGB precision.
Alpha blending builds a child on the [opaque format](format.vive) when filtering,
resizing or changing range. Oversized filters split at the geometric mean of the
two image dimensions. An unscaled frame can use the same planner to install a
direct converter.

The [gamma table](table.vive) computes all 65,536 coefficients using the target
math library. FFmpeg supplies native pixel descriptors, child and image
allocators, and filter callbacks. Children are published in allocation order,
including partially constructed states that must be safe to destroy.

The public differential compares the child trees, both full gamma tables,
rendered pixels, and allocation refusals with FFmpeg 8.1.1. Build stock and
Vive libraries and run

```sh
python3 ports/ffmpeg/swscale/cascade/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```
