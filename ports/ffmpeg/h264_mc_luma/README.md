# H.264 quarter-pixel motion compensation

FFmpeg 8.1.1's H.264 decoder can install the checked Vive quarter-pixel table after its regular architecture dispatch. The table predicts luma and full-resolution 4:4:4 chroma at all 16 fractional positions. Each put or average callback handles 4×4, 8×8 or 16×16 samples at 8, 9, 10, 12 or 14 bits on little-endian hosts. Subsampled chroma has its own [eighth-pixel port](../h264_mc_chroma/README.md). Motion-vector decoding, reference and edge selection, weighting, deblocking, scheduling and the other codecs that use FFmpeg's shared quarter-pixel table retain their normal implementation.

Vive computes the horizontal and vertical six-tap filters, quarter-position mixtures, clipping and destination rounding. A diagonal first stores unrounded horizontal sums in 32-bit lanes, then rounds after the vertical pass. FFmpeg provides the storage, signed stride and valid source extent. Two stack spans hold at most 512 prediction bytes and 1,344 intermediate bytes per callback. The predictor completes its source borrow before the writer touches the destination. This works for distinct references and for two fields in the same picture. [Vive implementation](qpel.vive) · [H.264 registration](register.patch) · [Adapter](h264_mc_luma_adapter.h) · [Upstream interpolation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264qpel_template.c)

On Linux x86-64, the stock, checked and separately instrumented FFmpeg decoders produced identical 27,070,464 raw bytes across 530 frames in 28 streams. Instrumentation observed 87,591 completed predictions and writes, including 80,039 luma calls and 3,776 on each of Cb and Cr. The six generated bidirectional streams each reached every width, phase and operation at their selected depth. The decoder used edge emulation 19,336 times, long-term references 5,040 times and current-picture field references 48 times. A separate calculation from the original PCM anchors checked 5,760 predicted luma samples at first-subpartition corners and centers. ASan/UBSan covered 3,840 portable callback comparisons in both stride directions and four short-view refusals. Changing only the checked diagonal shift from 10 to 9 changed 24,558 output bytes across the eight predicted pictures while preserving all sixteen PCM anchors. The records include stream-discovery calls. [Per-stream results](x86_64.json) · [Independent PCM-anchor oracle](oracle.py)

The initial scalar Linux replay rebuilt both exports from luma source `870fa66cc2fb922484a8ac1d63790aab59857583` using Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` and its runtime. Lean 4.19.0 built the named compiler. Clang 18.1.3 compiled the release and GCC 13.3.0 instrumented the direct comparison. Both generated C files matched the initial emission byte-for-byte. Relinking the decoder and rerunning the full comparison reproduced the complete [Linux result](x86_64.json).

The selected packed-row implementation reproduced that complete record. Full-decoder measurements compare stock FFmpeg, the scalar port and the packed port on six streams. [Performance, harness and raw data](performance.md)

The four-sample 8-bit filters subsequently reduced full-decoder CPU time on three upstream streams. Stock FFmpeg remained faster, and the 10-bit vertical callbacks regressed. [Fractional filtering and conformance results](fractional.md)

For a full replay, set `STOCK` to a matching pinned H.264 stock build, `WORK` to a scratch directory and `EXTENDED` to the 20-stream reconstruction corpus specified in [the predictor comparison](../upstream/h264_pred.md). The default comparison without `--extended` still includes Baseline, High, High10, all six generated B-picture streams and both complementary-field streams.

```sh
PORT=ports/ffmpeg/h264_mc_luma
python3 "$PORT/native_build.py" --out "$WORK" --archive "$FFMPEG_ARCHIVE" \
  --native-c "$CORE/.lake/build/bin/nativeC" --cc clang
python3 "$PORT/check.py" --stock "$STOCK" --vive "$WORK/vive" --extended "$EXTENDED" \
  --native-c "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --cc clang --guard-cc gcc --report "$WORK/qualification.json"
```

The checked interpolation adapts FFmpeg's LGPL-2.1-or-later H.264 quarter-pixel code, copyright Michael Niedermayer. The configure option requires `--enable-version3`. [Upstream licenses](../upstream/licenses)
