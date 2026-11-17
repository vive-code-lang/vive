# Shared MPEG synthesis DSP

FFmpeg calls `ff_mpa_synth_filter_fixed` from Musepack SV7/SV8 and `ff_mpa_synth_filter_float` from QDM2. Both enter the checked slot controller. It invokes the DCT at the caller's current ring offset, invokes the independently selected window, and advances the ring by 32 words modulo 512. The FFmpeg decoder keeps its separate error-returning synthesis admission.

The scalar DCT and window functions also enter the checked numerical workers directly. The public filter recognizes AArch64 NEON windows, the x86-64 SSE window, and x86 SSE2 and AVX DCTs by function address. Other callback addresses receive the original arguments. When PCM overlaps active coefficients or history, the selected window callback performs its in-place writes in the original order. Float SIMD windows ignore the dither argument, including a null pointer. The scalar float window consumes the initial dither and clears it. Fixed windows publish the 24-bit residual.

The fixed window reads 512 caller coefficients. AArch64 NEON also reads coefficient 512 for a discarded lane that can set FPSR.QC. The float SSE window consumes the caller's packed 768-word layout. AArch64 alternate NaN handling and x86 register operand order affect the float result when more than one input is a NaN. The build runs the pinned scalar DCT with the target compiler to select its observed instruction order. Cross builds can supply `TARGET_EXEC` to run the probe. An unclassified scalar DCT continues through FFmpeg's scalar callback.

## Qualification

`check.py` links the same public client independently to stock and checked builds. It compares PCM, the complete ring, offsets, dither, floating-point status and callbacks under fixed, float, scalar and accelerated dispatch. It also decodes the official FATE Musepack SV7/SV8 files, both QDM2 movies and an MP3 conformance file. [Recorded comparisons](qualification.json)

```sh
python3 ports/ffmpeg/mpaudio/synth_dsp/check.py \
  --stock /path/to/stock-build --checked /path/to/checked-build \
  --samples /path/to/fate/samples --work /tmp/mpa-synthesis-check
```

The unmodified Xeon SSE callback reads an uninitialized `sumc[16]` while calculating a planar sample that it later overwrites. Priming the prior stack with zero, a subnormal or a signaling NaN produced identical PCM and three different MXCSR flag sets. The checked window uses zero for that unused operand. The raw comparison retains every difference. The separate control initializes that single word in stock's x86 translation unit and compares all output and status fields against the same captured checked rows. [Stock reproducer](stack_status.c)

```sh
python3 ports/ffmpeg/mpaudio/synth_dsp/padding_control.py \
  --stock /path/to/x86-stock-build --work /tmp/mpa-synthesis-check
```
