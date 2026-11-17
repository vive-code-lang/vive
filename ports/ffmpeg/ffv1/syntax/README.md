# FFV1 bitstream headers

The registered FFV1 parser and software decoder read configuration records for versions 2–4 and frame headers for versions 0–1 in Surface. The same signed-symbol reader decodes quantization runs, custom probability transitions, initial probability predictors and the decoder’s range-coded residuals.

- [Header parsing](headers.vive) controls field order, version gates, layout changes, slice limits, CRCs and diagnostics. It publishes each field at the point where FFmpeg makes it visible, including fields set before a damaged header fails.
- [Quantization](quantizer.vive) expands run lengths into five signed 16-bit tables. [Predictors](predictors.vive) reconstruct custom probability tables across contexts. Both use the [shared range coder](../../range_coder/README.md).
- [Pixel formats](format.vive) selects the native layout, preserves the decoder’s packing state and distinguishes an unsupported layout from an invalid parameter change. The C adapter maps the selection to FFmpeg’s pixel-format enum and uses FFmpeg’s allocator and logger.

To build against FFmpeg 8.1.1 and compare the registered procedures with its original C entry points, run these commands from the repository root.

```sh
P=ports/ffmpeg/ffv1/syntax
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT" --core core
python3 "$P/check.py" "$OUT"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-vsynth1-ffv1-v0 fate-vsynth1-ffv1-v2
```

The direct comparison covers partial writes, allocation failure, signed quantizer entries, register consumption and diagnostic text. Its format matrix exercises all 61 layouts the pinned decoder can select. The [freestanding FFV1 v3 codec](../v3/README.md) also runs without FFmpeg.
