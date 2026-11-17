# Floating DSP

FFmpeg's internal `AVFloatDSPContext` contains twelve operations used by audio
codecs and filters. The `float_dsp` provider installs Surface implementations in
that table and supplies the two `ff_scalarproduct_*_c` entry points. Enable it
with `--enable-libvive-float-dsp` in the configured FFmpeg build.

- `selection.vive` chooses arithmetic and load order from the CPU capabilities
  detected by FFmpeg. The C adapter allocates the context and installs callbacks.
- `maps.vive` implements products, scaling, accumulation, butterflies and
  overlap/add. `views.vive` reads the shared part of an input through the writable
  destination. Reversal and windowing stage exactly the group loaded before a
  native kernel writes overlapping samples.
- `dot.vive` accumulates and reduces in the order of the selected implementation.
  Filters can import the same reduction directly. The RISC-V vector leaf uses
  the processor's chosen vector length and reduction tree.
- `arm.vive`, `power.vive` and `x86.vive` express instruction semantics that
  affect observable results, including exception flags and which operand's NaN
  payload survives. The remaining helpers operate on the caller's floating-point
  environment.

Run the registered callback comparison against a configured stock 8.1.1 build.

```sh
python3 ports/ffmpeg/avutil/float_dsp/check.py --build /path/to/ffmpeg-build
```

The test links both implementations, forces the available dispatch profiles and
compares returned bits, written samples and sticky exception flags across the
four rounding modes. It exercises disjoint and in-place vectors, short windows,
reduction tails and both settings of the bit-exact preference.
For cross builds, pass the target compiler with `--cc`, set `AR` to its archiver,
and use `--target-exec` or `TARGET_EXEC` for the emulator and its CPU options.

A filter with fresh output storage can import `dsp_multiply_f32` or
`dsp_multiply_f64` from `maps.vive`. Pass both source planes, the destination,
a 128-byte mutable work area aligned at 16 bytes, the arithmetic profile and
the byte order. `dsp_product_profile` in `selection.vive` takes
`FF_VIVE_FLOAT_NATIVE`, the capabilities from `ff_vive_float_dsp_features`
in `float_dsp_features.h`, and a Boolean selecting binary64.
`dsp_dot_profile` takes the same capabilities and width and selects the reduction
for `dsp_dot32` or `dsp_dot64`.

The eight-sample x86 FMA3 dot can raise an additional exception if its caller
leaves a signaling NaN in an unused upper XMM lane. The returned dot is
independent of that incoming register state.
