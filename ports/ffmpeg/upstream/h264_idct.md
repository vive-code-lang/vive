# H.264 8-bit 4×4 inverse transform

The opt-in `--enable-libvive-h264-idct` build installs checked Vive implementations of `H264DSPContext.idct_add` and `idct_dc_add` after FFmpeg selects its architecture-specific functions. It installs them for 8-bit little-endian decoding. All other slots retain FFmpeg's normal selection, including the grouped macroblock transforms, 8×8 transforms, bypass paths and higher bit depths.

FFmpeg supplies the predicted pixels, a signed byte stride and a separate live block of 16 native `int16_t` coefficients. The C adapter derives the lowest-address row and the span containing all four rows. Vive checks the two byte-view lengths and the exported wrapper checks their separation. Vive handles sign extension, both inverse-transform passes, first-pass 16-bit narrowing, rounding, pixel saturation and coefficient clearing. The full transform clears all 16 coefficients. The DC-only transform clears just the first coefficient, as upstream does. FFmpeg still owns allocation, valid pointer origins, the DSP table and transform selection. The generated C compiler and host ABI remain trusted.

The checked source adapts FFmpeg's LGPL-2.1-or-later reference implementation. The upstream pin is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Packed reads are available from Core commit `32b6a25`, with signed extension and arithmetic shift from `43dbca2`. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264idct_template.c)

Run from the repository root with the pinned FFmpeg archive available in the shared port cache. Set `H264_ENCODER` to an FFmpeg executable with 8- and 10-bit libx264 encoding support.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/upstream/h264_idct_build.py
python3 ports/ffmpeg/h264_idct_check.py --sanitize --encoder "$H264_ENCODER" \
  --json .research-cache/ffmpeg/h264-idct/result.json
```

The native checker compared 4,708 synthetic cases against the unmodified FFmpeg C object, including full-range coefficients, both stride signs, overlapping rows, odd byte alignment and padded rows. All 12 short-view, extreme-stride and alias refusals preserved the supplied buffers and scalar output. ASan and UBSan passed 134 exact-allocation cases in the generated checked C.

The 12-frame Baseline, High and High 10 streams each decoded byte-for-byte like stock. A private relink recorded both sides of each checked call during real decoding and replayed the predicted pixels and coefficients against the stock C function. Baseline made 728 full calls and 10 DC-only calls. High made 400 full calls and 17 DC-only calls. High 10 made zero checked calls. Both 8-bit streams included positive and negative coefficients. Their observed decoder stride was +64 bytes; negative strides were tested directly. This run records correctness, with no speed or whole-decoder replacement claim.
