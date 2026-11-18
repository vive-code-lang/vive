# Color primaries and matrix transforms

`--enable-libvive-sws-matrix` runs FFmpeg 8.1.1's color transform procedures
from `libswscale/csputils.c` in Surface. Its read-only PQ lookup table keeps
the upstream symbol and representation.

[Matrix operations](matrix.vive) multiply and apply binary32 matrices and
invert them using binary64 cofactors. When two native arguments overlap,
the adapter represents their storage in one bounded frame, so an earlier
output can affect a later read through the other pointer.

[Chromaticity](chromaticity.vive) shares the checked FFmpeg rational
arithmetic used by the scaler graph. It reduces each CIE coordinate
calculation and tests gamut containment with the original integer comparisons.
[Primary transforms](primaries.vive) build RGB↔XYZ and RGB↔LMS matrices
and apply CAT16 white-point adaptation. The IPT basis stores the fixed
binary32 product of the HPE and four-percent crosstalk matrices before
applying a frame's white point.

Run the numeric and rendering comparisons against independently linked builds.

```sh
python3 ports/ffmpeg/swscale/color_matrix/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
python3 ports/ffmpeg/swscale/color_lut/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link" --out "$build/color-check"
```

The matrix comparison covers all available FFmpeg primary sets, arbitrary
signed or unreduced coordinates, shared operands and degenerate transforms.
It compares every finite nonzero value bit-for-bit. NaN payloads or signs
can differ for undefined transforms. For a singular matrix the test
compares the positions of infinities. For an invertible stress matrix with
subnormal input it records differences in the sign of exact zero cofactors.
The independent HDR/LUT comparison checks the raw output bytes.
