# VP5 software decoder

FFmpeg’s `vp5` decoder uses [header.vive](header.vive) for frame admission and coded dimensions, [models.vive](models.vive) for adaptive probabilities and signed motion-vector adjustments, and [coefficients.vive](coefficients.vive) for block entropy. The VP5-specific [deblocking kernel](edge.vive) applies the original signed correction in either orientation. FFmpeg supplies the public codec descriptor and the live range-coder and frame storage.

The decoder shares macroblock traversal, DC prediction and rendering with [VP6](../vp56/README.md). The registered `vp5` and `vp56` features can also run with the checked `vpx-range`, `hpel`, and `videodsp` providers. Run upstream `fate-vp5` against a checked build and use the [public decoder differential](../vp56/check.py) on the original AVI.
