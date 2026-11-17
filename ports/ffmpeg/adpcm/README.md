# Yamaha ADPCM and Dreamcast AICA

FFmpeg registers the Surface packet decoder for `adpcm_yamaha` and `adpcm_aica`. Both use a signed 16-bit predictor and an adaptive scale. Yamaha interleaves its channels by nibble. Dreamcast AICA puts each channel in a separate byte-aligned stream. The checked procedures count samples, walk the packet, clip the predictors and write directly into FFmpeg’s audio frame. FFmpeg supplies frame allocation, channel layouts and the per-channel state that survives between packets.

Build from the repository root with its Core compiler and the pinned FFmpeg 8.1.1 archive.

```sh
python3 ports/ffmpeg/adpcm/build.py stock --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/adpcm/build.py vive --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/adpcm/check.py --build "$OUT" --out "$OUT/results"
```

The check runs FFmpeg’s Yamaha and Yamaha trellis roundtrip FATE references. It decodes equivalent mono and stereo WAVE and Dreamcast STR streams over files and pipes. Its public libavcodec client also covers odd planar packets, refused frame allocation, predictor clipping, flush and frames retained across decoder teardown. The reference encoder used by FATE is FFmpeg’s Yamaha encoder.

The Yamaha algorithm and adaptation factors derive from `libavcodec/adpcm.c` and `libavcodec/adpcm_data.c` in FFmpeg 8.1.1, under LGPL-2.1-or-later.
