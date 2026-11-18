# VVC fractional-sample interpolation

The VVC decoder supplies a signed filter row for each active axis. [pixels.vive](pixels.vive) reads those rows in tap order and uses the [shared H.265/H.266 interpolation](../interpolation.vive) to produce an intermediate prediction, ordinary pixels, or weighted pixels. HEVC uses the same worker with its fixed phase tables. Both read the reference plane before acquiring the destination, so a destination can overlap the source.

The registered VVC table covers both components, seven block widths, four fractional-axis combinations, and three output modes at each of 8, 10, and 12 bits. The architecture initializer keeps its choices for the other DSP families. [Scaled reference-picture interpolation](../vvc_scaled_filters/) is a separate operation because the sample position and filter phase can change at each output pixel.

```sh
python3 build.py vive --archive /path/to/ffmpeg.tar.gz --out /tmp/vvc-interpolation
python3 check.py /path/to/stock /tmp/vvc-interpolation/vive
```

The probe uses the real registered FFmpeg objects and all published coefficient banks. It compares complete guarded output buffers to the scalar stock kernels and checks that enabling native CPU dispatch preserves the checked interpolation callbacks.
