# Floating Layer III inverse transform

The registered decoder uses the same Surface granule computation for its strict and ambient floating-point entries. The scalar worker applies the long or short inverse transform, updates the overlapping samples from the previous granule, and drains inactive bands. The x86 packed worker follows the grouped and trailing-column operations in FFmpeg’s `x86/imdct36.asm`. The registered x86 callback identifies the selected implementation by function pointer.

The arithmetic module selects the rounding and subnormal behavior. The strict entry accepts its original scalar and packed profiles and refuses an unsupported floating-point environment before writing the output planes. The ambient entry accepts the following native instruction orders. Its scalar profile uses the low bit for contraction.

| Profile | Packed callback | Scalar instruction order |
| --- | --- | --- |
| 0 | Generic | x86 split |
| 1 | SSE3 or SSSE3 | AArch64 fused |
| 2 | SSE2 | AArch64 split |
| 3 | AVX | x86 fused |

Instruction order matters when two inputs carry different NaNs. An x86 packed instruction quiets and copies the first NaN operand. The legacy and AVX encodings can use different operands as the destination. Contracting the scalar negative multiply-add also changes how a NaN sign propagates. The workers execute the arithmetic that raises the native floating-point flags and preserve the payload and sign selected by the qualified instruction orders.

The [qualification receipt](ambient-results.json) records the Apple M5 Max and Intel Xeon 8573C builds. The direct probe compares all three planes and sticky flags across rounding and subnormal controls, scalar contraction builds, and forced dispatches. It also tests each pair of source bins and the previous overlap with separately tagged NaNs. The media observer inserts the release dispatcher at both Layer III IMDCT call sites and records which checked worker produced each granule. Alternate contraction builds use the direct probe.

```sh
python3 ports/ffmpeg/mpaudio/float/imdct/check.py --stock "$STOCK" \
    --ambient --samples "$MP3_SAMPLES" --work /tmp/mp3-hybrid-check
```

On x86, pass `--order-object` with the registered `libavcodec/x86/mpegaudiodsp.o` to use its callback classifier. `--emitted` and `--host-emitted` accept pre-exported C for qualification on a second machine. `--scalar-flags` accepts an additional native compiler option for the scalar control.
