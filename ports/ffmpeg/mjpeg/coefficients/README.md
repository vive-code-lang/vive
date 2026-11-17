# JPEG DCT coefficient decoding

The registered MJPEG decoder calls Surface for sequential blocks, first and refinement scans of progressive DC and AC coefficients, and signed DC differences used by lossless scans. Surface updates the predictor, applies quantization and the IDCT permutation, and carries the end-of-band run and last nonzero coefficient across blocks. Both the standalone and registered decoders use the same signed amplitude and end-of-band arithmetic. [Coefficient readers](block.vive) · [Shared amplitudes](../amplitude.vive)

FFmpeg supplies its configured VLC tables, bit reader and frame storage. A DC symbol publishes its bit position as soon as the decoder consumes it. AC reading uses a local cursor and publishes it on success. If a malformed run fails after writing part of a block, earlier stores and the previous published cursor are visible to the caller. [FFmpeg adapter](jdct_adapter.h)

The optional configure switch is `--enable-libvive-mjpeg-coefficients`. The combined build enables it on the selected FFmpeg and keeps the stock binary as a control. From the repository root, `build` can point at the combined build directory with `stock`, `vive` and `link` children.

```sh
python3 ports/ffmpeg/mjpeg/coefficients/check.py \
  --stock "$build/stock" --link "$build/link" --work /tmp/vive-jpeg-coefficients

python3 ports/ffmpeg/mjpeg/coefficients/media.py \
  --stock "$build/stock" --vive "$build/vive" --files "$samples"/*.jpg \
  --report /tmp/vive-jpeg-coefficient-media.json
```

The direct test compares every coefficient, the bit position, predictor, run, last nonzero coefficient and diagnostic with FFmpeg's own static functions. It exercises both bit-reader bounds configurations and both coefficient byte orders. The media test compares complete tool output and interrupts entropy data during each kind of scan represented in the supplied images. Include 8- and 12-bit sequential and progressive images to exercise each path.
