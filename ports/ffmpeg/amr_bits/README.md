# AMR decoder bit reordering

Both FFmpeg AMR decoders use the same table-driven operation to unpack a speech frame. `reorder.vive` clears the frame and gathers the bits for each field. The narrowband tables hold bytes and the wideband tables hold native-endian 16-bit words. FFmpeg supplies the selected table, its size and the destination frame through its existing decoder callback. The speech synthesis and decoder state remain in FFmpeg.

Build stock and Vive from the same FFmpeg 8.1.1 archive. The Vive build enables `--enable-libvive-amr-bits`. Pass `--local-exports` to compile the checked routine inside the decoder translation units.

```sh
python ports/ffmpeg/amr_bits/build.py stock --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_bits/build.py vive --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_bits/check.py --stock "$build/stock/ffmpeg" --selected "$build/vive/ffmpeg" --out "$results"
```

The comparison decodes all 17 speech modes to signed 16-bit and floating-point PCM. It also exercises mode changes, multichannel headers and truncated final frames. Supply a directory of `.amr` or `.awb` files with `--extra-inputs` to compare additional recordings. The checker keeps the complete PCM and diagnostics for each program.
