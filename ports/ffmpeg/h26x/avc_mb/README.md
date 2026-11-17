# AVC macroblock reconstruction

With `--enable-libvive-avc-mb`, the H.264 decoder calls Surface for macroblock reconstruction across monochrome, 4:2:0, 4:2:2 and 4:4:4 pictures. The entry replaces the bodies of FFmpeg’s depth-specialized macroblock and motion compensation templates. The registered codec continues to select its prediction, IDCT, qpel, chroma, weighting and edge-extension DSP callbacks. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_mb.c)

- [frame.vive](frame.vive) selects frame or field strides, rewrites MBAFF reference indices, reconstructs bounded PCM planes, and orders intra prediction and residual updates for each chroma format.
- [luma.vive](luma.vive) selects the block predictor and residual operation using the coded transform, neighbor availability, nonzero counts and profile. It scatters luma DC values in lossless mode. [border.vive](border.vive) exchanges the appropriate top and neighboring pixel spans around intra prediction.
- [motion.vive](motion.vive) lays out the reference and destination rectangles, accounts for field parity and fractional positions, chooses edge extension, and applies single, average or weighted motion from each reference list. Frame progress is requested through FFmpeg’s existing wait interface. [Surface wait provider](../avc_wait/)

From the repository root, set `archive` to the pinned FFmpeg codeload archive and `samples` to the FATE sample directory.

```sh
provider=ports/ffmpeg/h26x/avc_mb
out=/tmp/vive-avc-mb
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
python3 "$provider/check.py" "$out/stock" "$out/vive" "$out/link/libvive_avc_mb.a" \
    "$samples/h264-conformance/CAMP_MOT_MBAFF_L30.26l" \
    "$samples/h264-444/444_10bit_cavlc.h264" \
    --damaged "$samples/h264-444/444_10bit_cabac.h264"
```

The direct probe compares complete pixel and border-cache allocations and checks PCM row canaries and byte order. The command decodes each supplied stream with one and four threads. Add `--gray` when both builds use FFmpeg’s `--enable-gray` option to compare grayscale output as well.

The 2011 `444_10bit_cabac.h264` sample produces an invalid intra prediction mode in stock 8.1.1. Repeated stock decodes returned different checksums for concealed frames on M5. The damaged-stream check compares exit status, normalized diagnostics and output through the first decoding error with `-xerror`. The valid 8-, 9- and 10-bit CAVLC samples have deterministic decoded frame checksums.
