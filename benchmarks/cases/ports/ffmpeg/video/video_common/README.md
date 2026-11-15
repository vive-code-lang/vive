# Video fixtures

From the repository root, run `./benchmarks/bench check swscale-planar-yuv420-rgb0` to check this workload or `./benchmarks/bench run swscale-planar-yuv420-rgb0` to time it. Maintained shapes: `swscale-planar-yuv420-rgb0`, `ffmpeg-transpose-rgba-padded`. Additional catalog shapes are selectable by explicit name; use `./benchmarks/bench list '*'` to find them.

The ordinary benchmark runner ships the recorded input and expected bytes with each kernel. Inputs, reference decoding and buffer construction run before the timer. A batch restores mutable coefficient blocks, Adam7 previous rows and writable field-order planes before starting its clock. Each measured call crosses the native ABI.

| Fixture | Source and selection |
| --- | --- |
| `idct-capture.bin` | 128 evenly spaced records in each class from the recorded 34,901 full H.264 transforms and 990 DC transforms. Each 101-byte record retains the signed stride, original pixels and coefficients, reconstructed pixels and cleared coefficients. [Original capture](../../../../../../ports/ffmpeg/results/h264-idct/README.md) |
| `h264-intra.bin` | FFmpeg's portable n8.1.1 callbacks produce 48 directional 4×4 records and 32 planar chroma records with both stride signs. The xorshift seed is 264, as in the original guard. Each record holds the pre-call plane and every expected destination pixel. [Generator](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_common/h264_intra_capture.c) · [Original guard](../../../../../../ports/ffmpeg/upstream/h264_pred_guard.c) |
| `qoi-*.rgba`, `qoi-*.qoi` | The first twelve rows from the original 128×96 repeating and noisy RGBA images. The stock FFmpeg 8.1.1 QOI encoder produces the packet bytes independently. [Original content generator](../../../../../../ports/ffmpeg/upstream/qoi_timing.py) |
| `png-scanlines.bin` | Raw and previous rows of the original 128×96 and 512×384 repeating/noisy images. Adam7 selects the middle row for each filter within each of its seven passes. Ordinary noisy selects four evenly spaced rows per filter. The C++ driver encodes residuals from the PNG predictor rule and checks every reconstructed byte. [Registered PNG corpus](../../../../../../ports/ffmpeg/upstream/png_timing.py) · [Selection](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_common/png_fixture.py) |
| `cyuv-cases.bin` | Eight deterministic four-row packets for each of Creative YUV 176, Auravision 160 and uncompressed UYVY 176. The independent packet decoder supplies all three expected planes or the bottom-up packed rows. [Source and original film geometry](../../../../../../ports/ffmpeg/cyuv/pixels.py) |
| `../video_jpeg_scan/scans.tsv` | Stuffing positions, fill counts and terminators from the first scans of the original FATE `mxpeg/m1.mxg`, `jpegls/ilv0_rst.jls` and `jpegls/ilv1_rst.jls`. The driver generates fresh amplitudes at these positions. [Extraction script](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_jpeg_scan/fixtures.py) · [Historical scans](../../../../../../ports/ffmpeg/mjpeg/mjpeg_tables/README.md) |

To reproduce the QOI, PNG, CYUV and residual selection, run the following command from the repository root. Use stock FFmpeg [n8.1.1](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) and its `tests/reference.pnm` image for the noisy generator. The selected noisy samples derive from that upstream test asset. [FFmpeg license notices](../../../../../../ports/ffmpeg/upstream/licenses)

The following historical commands run from the [frozen benchmark checkout](../../../../../README.md#historical-performance-evidence), which retains those generators.

```sh
python3 benchmarks/cases/ports/ffmpeg/video/video_common/fixtures.py --ffmpeg "$STOCK/ffmpeg" \
  --reference "$FFMPEG_SOURCE/tests/reference.pnm" --out "$OUT"
clang -O2 -std=c11 -I "$STOCK" -I "$FFMPEG_SOURCE" \
  benchmarks/cases/ports/ffmpeg/video/video_common/h264_intra_capture.c -o "$OUT/intra-capture"
"$OUT/intra-capture" > "$OUT/h264-intra.bin"
python3 benchmarks/cases/ports/ffmpeg/video/video_jpeg_scan/fixtures.py "$FATE" > "$OUT/scans.tsv"
```

The archived field-order and vertical-flip plane sources come from `90adf58c2:ports/ffmpeg/fieldorder/plane.vive` and `64e5a9889:ports/ffmpeg/vflip/plane.vive`. The archived process measurements include FFmpeg's filter graph, ownership, format negotiation and rawvideo I/O. The registered native cases measure the plane change or descriptor calculation separately.

The [VP8 decoder fixtures](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_vp8_common/README.md) cover the two original packet-plan clips, live stock loop-filter and edge-emulation calls, registered entropy callbacks and both archived arithmetic-reader candidates. The [CABAC fixtures](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_cabac_common/README.md) cover residual, skip and reference-list calls.

The [JPEG marker fixture generator](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_jpeg_marker/fixtures.py) keeps only marker prefixes, tags and distances in the original MXPEG and JPEG-LS FATE files. The [JPEG-LS parameter capture](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/video/video_jls_parameters/capture.c) runs FFmpeg’s original reset and initialization routines on 360 sampled guard states, retaining all eleven scalar fields.

```sh
python3 benchmarks/cases/ports/ffmpeg/video/video_jpeg_marker/fixtures.py "$FATE" > "$OUT/markers.tsv"
cc -O2 -DHAVE_AV_CONFIG_H -I "$STOCK" -I "$FFMPEG_SOURCE" \
  benchmarks/cases/ports/ffmpeg/video/video_jls_parameters/capture.c "$FFMPEG_SOURCE/libavcodec/jpegls.c" \
  "$STOCK/libavutil/libavutil.a" -lm -pthread -o "$OUT/jls-parameters"
"$OUT/jls-parameters" > "$OUT/parameters.tsv"
```
