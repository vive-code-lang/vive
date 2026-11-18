# Motion comparison

FFmpeg's MPEG encoders choose motion vectors and macroblock modes by scoring candidate pixel blocks. Its video error concealer uses the same SAD callback to decide how to reconstruct a damaged intra picture. With `--enable-libvive-me-cmp`, these consumers receive a checked comparison bank through the existing MECmpContext interface. [Pinned comparison module](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/me_cmp.c)

- [Pixel scores](pixels.vive) cover absolute and squared differences, half-pixel interpolation, median prediction, vertical differences and weighted spatial noise. Callers can pass unaligned references or descending rows.
- [Metric selection and transforms](metrics.vive) admit the selected score, compute 8×8 Hadamard and coefficient magnitudes, and visit the two or four tiles of a wide block in encoder order.
- [Encoder scores](encoder.vive) estimate quantization noise, code length and rate-distortion cost using the encoder's selected forward transform, quantizer, reconstruction and VLC data. Bit and rate-distortion scores share the coefficient traversal. The optional [AVC transform score](encoder_gpl.vive) builds into its own archive and is linked only by GPL-enabled FFmpeg builds.

Some upstream x86 callbacks return different numeric scores from the portable implementation. The adapter preserves the selected arithmetic for saturating 8×8 Hadamard/coefficient scores and, with bit-exact mode off, approximate two-axis interpolation and vertical residuals. Clang selects the instructions for those Surface workers. Snow supplies its two optional wavelet scores through its separate DWT module.

## Run

Set `FFMPEG_ARCHIVE` to the FFmpeg 8.1.1 release source archive. Run from the repository root.

```sh
out=/tmp/vive-me-cmp
for mode in stock vive; do
  python3 ports/ffmpeg/me_cmp/build.py "$mode" --out "$out" --archive "$FFMPEG_ARCHIVE" --core core
done
python3 ports/ffmpeg/me_cmp/check.py "$out/stock" "$out/vive"
```

The checker compares native and portable CPU selection, bit-exact mode, signed strides, extreme coefficient values, dispatch refusal and half-pixel rounding. It also compares the encoder's mutable context and callback order, removes a slice from a noninitial MPEG-2 I-picture, and compares encoded MPEG-1, MPEG-2 and MPEG-4 packets across all enabled non-wavelet metrics.

On Apple M5, 16,436 callback records matched in the dedicated non-GPL and GPL builds. All 78 non-GPL encode comparisons and all 84 GPL encode comparisons matched stock byte for byte. The GPL build on an Intel Xeon Platinum 8573C also matched all 16,436 callback records and 84 encodes. In a combined M5 build containing the checked error concealer and comparison bank, deleting, truncating or zeroing the same I-picture slice produced identical stock frames and diagnostics. Each variant reached the checked SAD function 64 times. These measurements establish finite correctness coverage.

Portable SAD shares the [eight-lane interpolation](../hpel/rows.vive) with half-pixel prediction. FFmpeg installs its CPU-specific kernels over the portable bank during initialization. The comparison probe exercises both CPU selection modes.
