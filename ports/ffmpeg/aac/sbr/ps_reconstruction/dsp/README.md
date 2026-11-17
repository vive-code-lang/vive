# Parametric stereo DSP

FFmpeg installs eight callbacks for MPEG-4 parametric stereo. The Surface
kernels accumulate complex energy, apply gain, analyze the 13-tap hybrid
filter, interleave and deinterleave QMF bands, run the three-link decorrelator,
and interpolate the real or complex mixing matrix. Floating-point and
fixed-point decoders share these loops. Each specialization supplies its
arithmetic, including the fixed-point rounding before a sample is stored.
[Shared kernels](kernels.vive) · [Buffer layouts](layout.vive)

FFmpeg’s CPU flags select the numerical profile. The ARM, x86 and RISC-V
selectors install checked callbacks that reproduce their vector instructions’
rounding and reduction order. The RVV stereo matrix also depends on the
machine’s vector length. All other inputs use the portable kernel selected
by FFmpeg. [Portable registration](ffmpeg.patch) · [ARM NEON](arm/neon.vive) ·
[x86](x86/profile.vive) · [RISC-V vectors](rvv/profile.vive)

Run the callback and decoded-audio checks against a pristine FFmpeg 8.1.1
build and a build containing the SBR provider.

```sh
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/dsp/check.py "$stock" "$checked" "$samples"
```

The probe calls the registered tables with software CPU flags, compares
complete buffers and delay history, and exercises both stereo modes. It
then compares PCM from the two official PS recordings with software and
native CPU flags and runs their upstream FATE recipes. The scalar C control also
exercises subnormals, overflow, signed zero and nonfinite values. When both
results are quiet NaNs, it reports differences in sign and payload, which C
allows the target compiler to choose. The ISA probes compare the bits produced
by the original instructions.
