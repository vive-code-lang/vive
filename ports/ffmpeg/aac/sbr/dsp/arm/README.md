# ARMv7 SBR DSP

FFmpeg’s ARM selector installs fourteen callbacks when NEON is available.
Four QMF buffer permutations share the portable Surface implementations.
The energy, covariance, butterfly, prediction, gain and four noise callbacks
preserve the ARMv7 evaluation order and floating-point rules. The registered
gain and noise functions handle a padded pair before their scalar tail.
[Surface kernels](neon.vive) · [Covariance](correlation.vive)

The harmonic branch leaves its other complex component untouched. In the odd
tail FFmpeg uses scalar VFP for the final addition, including the imaginary
lane’s tail sign. The checked path keeps that operation separate from the
Advanced SIMD arithmetic used for vector pairs.

Run the differential check on an ARMv7 system using the pristine FFmpeg 8.1.1
build, the checked build, its SBR archive, and the FATE sample directory. For a
cross build, pass `--target-exec "qemu-arm-static -cpu cortex-a9"` and
`--ar arm-linux-gnueabihf-ar`.

```sh
python3 ports/ffmpeg/aac/sbr/dsp/arm/tests/check.py "$stock" "$checked" "$link/libvive_aac_sbr.a" "$samples"
```
