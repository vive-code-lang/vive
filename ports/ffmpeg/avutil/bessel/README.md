# Modified Bessel I0

FFmpeg calls `av_bessel_i0` while building resampling filters. The public libavutil entry uses the pinned Boost polynomial coefficients in Surface. Inputs through 15 use a rational function of the squared magnitude. Larger inputs use another rational function of the reciprocal, scaled by `exp(x) / sqrt(x)`. The host supplies its libm exponential. The remaining arithmetic runs through checked binary64 operations in the caller’s floating-point environment.

The coefficients retain the Boost Software License notice in [bessel.vive](bessel.vive). The [public client](registered.c) compares result bits, floating-point exception flags and errno across four rounding modes, including the branch boundary, exponent overflow, NaNs and signed zeros.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/bessel/registered.c \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-bessel
```
