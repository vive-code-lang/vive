# CELP speech filters

FFmpeg’s speech codecs share five filters in `libavcodec/celp_filters.c`. Configure with `--enable-libvive-celp` to route the original functions to Surface, including calls through `ff_celp_filter_init`. The codec keeps its existing input buffers, output buffers and history. The MIPS initializer selects the two checked instruction routines on the same hard-float, pre-Release 6 targets as FFmpeg.

| Surface module | Operation |
| --- | --- |
| [fixed.vive](fixed.vive) | Signed 16-bit circular convolution and all-pole synthesis, including the partial output written before a refused overflow |
| [fir.vive](fir.vive) | Circular addition with gain and floating-point finite impulse response synthesis |
| [synthesis.vive](synthesis.vive) | Floating-point all-pole synthesis with a four-sample recurrence and a scalar tail |
| [mips.vive](mips.vive) | MIPS floating-point synthesis and finite impulse response callbacks |

The adapters describe overlap to Surface through the shared [byte-range representation](../avutil/overlap_view.vive). This matters when writing an output sample changes a later coefficient or input. A caller that already has separate ranges can call `celp_disjoint` from Surface. Pass the original history followed by space for the new samples as one mutable byte view.

The C compiler can contract a multiply and an add, choose which NaN payload survives, or evaluate unused vector lanes that raise floating-point flags. Configure compiles the pinned upstream arithmetic and observes these decisions once with the actual FFmpeg flags. It writes the result to `ffbuild/celp_schedule.h`. The checked implementation uses that profile and respects the calling thread’s active rounding and denormal modes. The profile records operand order at coefficient setup, history and feedback. Arm VFP can then propagate a NaN through the instruction itself, including when the caller enables default-NaN mode. A cross build can run the same probe with FFmpeg’s `--target-exec`. Without a runner it uses the compiler defaults in [arithmetic.h](arithmetic.h).

Codecs that call the shared all-pole module directly can select it independently. Their build calls `celp.build.build_pole_probe`, declares `configure_patches=("celp/schedule.patch",)` in its package, and enables `vive_celp_profile` in its FFmpeg configure option. The options compose into one arithmetic probe. The codec adapter includes `<vive_celp/arithmetic.h>`. Preserve the full 64-bit `VIVE_CELP_BLOCK_SCHEDULE` along with `VIVE_CELP_TAIL_GROUP` and `VIVE_CELP_NEGATIVE_TAIL_PRODUCT`. Compile the checked exports with the same target and floating-point options as FFmpeg.

Compare the registered functions with an independent build of the pinned source.

```sh
python3 ports/ffmpeg/celp/check.py \
  --stock /path/to/ffmpeg-stock-build \
  --candidate /path/to/ffmpeg-checked-build
```

The client exercises integer overflow, overlapping writes, floating-point payloads and exception flags under directed rounding. On MIPS it also calls the original and checked callbacks selected by FFmpeg. Use `--runner` for a cross-built executable. FFmpeg’s FATE cases for AMR, G.723.1, G.728, QCELP, RealAudio, SIPR and WMA Voice exercise the filters through the codecs. G.729 also uses the shared synthesis filters.
