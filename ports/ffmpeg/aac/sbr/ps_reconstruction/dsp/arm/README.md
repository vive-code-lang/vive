# ARM Parametric Stereo DSP

FFmpeg selects five floating-point callbacks when NEON is built and available.
Both ARM variants select energy accumulation, complex scaling, the hybrid
filterbank and real stereo interpolation. ARMv7 also selects planar synthesis.
AArch64 selects complex stereo interpolation. The checked build registers
these Surface workers at the normal FFmpeg entry points. [Selector and kernels](neon.vive)

The filterbank preserves the two different four-lane reduction trees.
AArch64 fuses the later products into each lane. ARMv7 rounds every product
before adding it and flushes tiny results before rounding. Its vectorized energy
and scaling contracts consume at least two four-sample groups. The audio
decoder supplies that padding. [Arithmetic](arithmetic.vive)

The comparison exercises the selected callbacks on both ABIs, checks whole
float32 recordings against stock in native and forced-portable modes, and runs
FFmpeg's two Parametric Stereo FATE references and its DSP checkasm test.

```sh
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/dsp/arm/tests/check.py "$stock" "$checked" "$link/libvive_aac_sbr.a" "$samples"
```

For a cross build, pass `--target-exec "qemu-arm-static -cpu cortex-a9"` and
`--ar arm-linux-gnueabihf-ar`. Statically linked ARMv7 products can run directly
under that emulator.
