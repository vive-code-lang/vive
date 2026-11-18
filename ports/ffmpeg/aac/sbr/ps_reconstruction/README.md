# AAC Parametric Stereo reconstruction

The registered HE-AACv2 decoders reconstruct a stereo QMF frame from the mono frame and its intensity, coherence and phase envelopes. The float and fixed-point decoders use the same frame layout and traversal. Their arithmetic modules define floating-point evaluation, signed fixed-point products and rounding.

| Stage | Work in Surface |
| --- | --- |
| [Hybrid filterbank](analysis.vive) | Retain six input slots, split the low QMF bands, interleave the higher bands, and synthesize the two output channels. |
| [Decorrelation](decorrelation.vive) | Track transient energy by perceptual band and choose the all-pass, fourteen-sample or one-sample delay. |
| [Stereo mixing](stereo.vive) | Carry the last envelope between frames, remap parameters among 10, 20 and 34 bands, smooth phase, and interpolate the complex mixing matrix. |
| [DSP operations](dsp) | Filter and interleave hybrid bands, apply the delay network, and mix each pair of complex samples. The DSP table selects the appropriate ARM NEON, x86 or RISC-V Vector workers when those features are available. |
| [Coefficient generation](tables) | Build phase, hybrid-filter, mixing and fractional-delay tables during decoder initialization. FFmpeg builds configured with `--enable-hardcoded-tables` read their precomputed coefficients. |

The FFmpeg adapter lends typed arrays to the workers and invokes the selected DSP function pointers. All persistent state stays in FFmpeg's `PSContext`. The Surface implementation follows FFmpeg 8.1.1's Parametric Stereo decoder, DSP and table generators, copyright 2010 Alex Converse, under LGPL-2.1-or-later.

## Compare against stock FFmpeg

Use matching FFmpeg 8.1.1 builds with the float and fixed AAC decoders, MOV demuxer, and PCM encoders/muxers installed. The candidate enables `--enable-libvive-aac-sbr`. `SAMPLES` points to the upstream FATE sample root.

```sh
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/check.py STOCK_BUILD CHECKED_BUILD SAMPLES
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/tables/check.py STOCK_BUILD CHECKED_BUILD PROVIDER_HEADERS
make -C CHECKED_BUILD fate-aac SAMPLES=/path/to/fate-samples
```

The first command compares decoded PCM with default and forced-scalar CPU dispatch. Its frame driver also compares both QMF planes, delays, smoothing state, envelope matrices and phase history as the number of bands, envelope lengths and quantizers change. The second command compares all 5,280 coefficients in each arithmetic profile and applies to builds that generate their tables at runtime.

The runtime-table and precomputed-table builds on Apple M5 Max and Intel Xeon Platinum 8573C each matched 2,688 frame field images and 333,643,776 bytes of PCM. All 44 enabled upstream AAC FATE cases passed on each product. Both hosts also reproduced every runtime-generated coefficient exactly.

A GCC 13 ARMv7 build running under QEMU Cortex-A9 also matched the registered decoder across six CPU feature masks per profile, 52 media controls (344,064,000 PCM bytes) and 42 upstream AAC FATE cases. The ARMv7 planar synthesis kernel consumes full 32-slot rows starting at QMF band 3 or 5. [ARM DSP profiles](dsp/arm)

On emulated RV64, 96 successive-frame controls covered both arithmetic profiles and both table configurations at 128-, 256-, 512- and 1024-bit vector lengths. The complete checked product matched 64,512 native state fields (578,598,912 bytes) using both vector-length selection policies. The 48 runtime-table controls also matched unmodified FFmpeg.
