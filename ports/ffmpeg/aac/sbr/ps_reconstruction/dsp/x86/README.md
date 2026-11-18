# x86 parametric stereo

The registered floating-point decoder consults SSE, SSE3, SSE4 and FMA3
independently. SSE selects power accumulation, gain, both QMF layouts and
hybrid filtering. SSE3 selects power accumulation and both stereo matrices.
SSE4 selects deinterleaving. FMA3 selects the fused hybrid filter. Applications
can override each feature with FFmpeg’s CPU flags. [Dispatch and filtering](profile.vive)

The hybrid filter accumulates even and odd taps in separate lanes. SSE rounds
each product before adding it. FMA3 rounds each multiply-add once. The SSE
and SSE3 mixing operations also specify where products round and which NaN
operand wins. These choices affect the output when the host compiler targets
a processor with FMA. [Arithmetic](arithmetic.vive) · [Mixing](mix.vive)

Run the native x86 comparison against a pristine build with x86 assembly and
a build with the SBR provider. The optional export directory and runtime
headers also exercise the generated workers compiled for the host CPU.

```sh
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/dsp/x86/tests/check.py \
  "$stock" "$checked" "$samples" --exports "$link" --runtime core/runtime --cc clang
```

The probe compares the registered callback table for every available subset,
including independently forced flags. It compares raw arrays, padded writes
and signed filter strides against the selected FFmpeg workers. It also checks
the IEEE payloads of x86 overrides, full float PCM on two HE-AACv2 recordings,
and both upstream FATE references.
