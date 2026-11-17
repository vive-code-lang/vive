# H.264 skipped macroblocks and motion writeback

Both AVC entropy decoders use [skip.vive](skip.vive) to clear residual counts,
select P- or B-skip prediction and publish motion before the picture's type,
quantizer and slice number. The native job retains the originating decoder's
cache services. This preserves the CABAC and CAVLC specializations of FFmpeg's
private `h264_mvpred.h` functions.

The predictor and the cache services compose with the
[P-skip](../avc_mvpred/), [B direct](../avc_direct/) and
[shared decode cache](../avc_decode_cache/) providers.
[writeback.vive](writeback.vive) writes the selected motion and reference
planes for both skipped and ordinary macroblocks, along with the CABAC
motion differences and B-slice direct flags.

Build with the pinned FFmpeg 8.1.1 archive. The direct comparison runs the
original skip body and the checked worker through the same observed
dependencies. It compares the state visible at each call and after the final
picture update.

```sh
python3 ports/ffmpeg/h26x/avc_skip/build.py vive --out "$OUT" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/avc_skip/check_order.py "$STOCK" "$OUT/link/libvive_avc_skip.a"
make -C "$OUT/vive" fate-h264 SAMPLES="$FATE_SAMPLES"
```

Adapted from FFmpeg's [libavcodec/h264_mvpred.h](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_mvpred.h),
copyright 2003 Michael Niedermayer, under LGPL-2.1-or-later.
