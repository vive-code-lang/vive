# Lossless JPEG encoder

The registered FFmpeg `ljpeg` encoder writes predictive SOF3 JPEG. It accepts BGR24, BGR0, BGRA and planar 8-bit YUV 4:2:0, 4:2:2 and 4:4:4, including FFmpeg’s JPEG-range formats. Each format supports all three public predictor settings.

[Packed scans](packed.vive) apply the reversible color transform and predict against the preceding row. [Planar scans](planar.vive) walk minimum coded units in component order. Both use the [decoder’s predictor](../lossless_scan/prediction.vive), [JPEG amplitude coding](../amplitude.vive), and the [checked bit writer](../../avcodec/put_bits.vive). The [frame procedure](frame.vive) sizes and acquires the packet, propagates errors and calls the [common MJPEG writer](../writer) for headers, ICC profiles, byte stuffing and the trailer.

An odd planar dimension can place the last coded sample in frame padding. The encoder uses those bytes when they lie inside the borrowed AVBufferRef. At an inaccessible edge it repeats the last visible column or row. This lets a caller supply a tightly allocated plane with either row-stride sign. The [public check](check.py) puts each plane against an inaccessible page and verifies visible pixels with the original FFmpeg decoder.

The check also compares complete stock packets across all formats and predictors, retains them through encoder close, and exercises interlaced fields, split ICC profiles, oversized-profile recovery and range admission.

```sh
python3 ports/ffmpeg/mjpeg/lossless_encode/check.py \
  --stock "$build/stock" --vive "$build/vive" --work "$work"
```
