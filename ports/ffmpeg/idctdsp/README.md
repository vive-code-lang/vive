# Inverse DCT

JPEG and MPEG-family decoders install an in-place inverse transform, pixel replacement, pixel addition, and a coefficient permutation in FFmpeg's `IDCTDSPContext`. The Surface selector uses the requested algorithm, coded depth, reduced resolution, studio profile and available CPU implementations. A 10-bit MPEG-4 studio callback consumes signed 32-bit coefficients and supports pixel replacement only. The native binding supplies typed FFmpeg callback addresses and a bounded byte span for positive or negative row strides.

- `basis.vive` holds the integer cosine butterfly, DC shortcut and precision-dependent rounding shared with the standalone JPEG decoder. `simple.vive` applies it to FFmpeg blocks. It preserves both pixels and caller-visible block writes, including the packed x86 pixel callback's scratch values.
- `reference.vive` implements the IJG inverse transform at 8×8, 4×4, 2×2 and 1×1. Sparse odd-frequency combinations use slightly different fixed-point coefficients in the upstream butterfly.
- `faan.vive` models the floating-point AAN rotations and the point at which each intermediate narrows. `xvid.vive` implements the Walken transform, including packed saturation. `altivec.vive` implements PowerPC's rounded fractional multiply-add butterfly.
- `layout.vive` maps scan order to the transform's input layout and clips samples into a strided plane. The decoder registration supplies the target's pixel-add behavior at the signed halfword boundary.

The same checked workers cover scalar, AArch64 NEON, 32-bit ARM, x86 SSE2/AVX, PowerPC AltiVec, LoongArch LASX and MIPS MSA/MMI. RISC-V RVV changes only pixel clipping. The profile controls round-off, saturation and which coefficients the caller sees after a put or add operation. FFmpeg still supplies CPU capability flags and the native callback table.

The callback comparison takes a configured FFmpeg 8.1.1 build and checked provider library. The media comparison takes two executables and the official FATE samples.

```sh
python3 ports/ffmpeg/idctdsp/check.py --stock "$stock_build" --link "$link" --work "$scratch"
python3 ports/ffmpeg/idctdsp/media.py --stock "$stock_build/ffmpeg" --candidate "$vive_build/ffmpeg" --samples "$samples"
```

The reference implementation is based in part on the work of the Independent JPEG Group. The Surface implementation replaces its expanded sparse branches with common rotations and their exact coefficient adjustments. See the [original IJG notice](../fdctdsp/IJG-LICENSE.txt).

Loongson MMI packs signed halfwords into unsigned bytes. Negative input saturates to zero. QEMU 11.1.3 drops the high bits of negative input in its `PACKUSHB` helper, which affects pixel replacement and residual addition under emulation. [Instruction manual, C.6](https://dl.romanrm.net/loongson/info/Loongson2FUserGuide.pdf) · [QEMU implementation](https://gitlab.com/qemu-project/qemu/-/blob/v11.1.3/target/mips/tcg/lmmi_helper.c)
