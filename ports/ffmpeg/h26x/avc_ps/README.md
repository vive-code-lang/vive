# AVC parameter sets

Both the registered H.264 parser and software decoder use libavcodec’s sequence and picture parameter-set readers. The `--enable-libvive-avc-ps` build takes their bitstreams through the shared Surface H.26x reader. The sequence reader decodes HRD/VUI, validates dimensions and crop, and reuses an equivalent stored SPS. The picture reader retains its selected SPS, builds the quantization tables and replaces the stored PPS only after the whole parse succeeds. [Sequence reader](sps.vive) · [Picture reader](pps.vive)

Each scaling list predicts from a previous plane, its SPS or the standard’s default. The decoder reads signed deltas in zigzag order and preserves its bit position on refusal. Inverse quantization shares identical matrices in each six-plane bank. The Surface implementation computes both the coefficients and the six selected bank indices. FFmpeg’s ABI adapter binds its native row pointers to those banks. [Scaling and quantization](matrices.vive) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_ps.c)

The native services provide FFmpeg parameter storage, reference counting, logging and image-size validation. The SPS reader calls the common H.26x VUI reader through its FFmpeg interface. The combined build selects that reader’s separate Surface provider. [Common VUI](../vui/)

From the repository root, set `archive` to the pinned FFmpeg codeload archive and `samples` to the upstream FATE sample directory.

```sh
provider="$PWD/ports/ffmpeg/h26x/avc_ps"
out=/tmp/vive-avc-ps
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
python3 "$provider/check.py" "$out/stock" "$out/vive" --samples "$samples/h264-conformance"
make -s -C "$out/stock" -f Makefile -f "$provider/../service_check.mk" avc-ps-matrices \
    CHECK_OUT=avc-ps-matrices CHECK_SOURCE="$provider/matrices_check.c" CHECK_LIB="$out/link/libvive_avc_ps.a"
"$out/stock/avc-ps-matrices"
```

The API probe exercises stored-object identity, ownership across replacement and teardown, reference sharing, per-plane tables, error status and the exact bit cursor. The standalone matrix comparison uses pinned FFmpeg’s private routines to check partially updated matrices, alias selection and the untouched parts of the physical dequantization buffers.
