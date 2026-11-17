# Quick Sync rate control

FFmpeg’s AVC, HEVC, MPEG-2, VP9 and AV1 Quick Sync encoders share a rate-control selector. Surface resolves competing requests, chooses a quality- or bitrate-driven mode, and chooses the default quantizer when neither was requested. The active SDK determines whether video conferencing and average variable bitrate are available. The adapter maps the result to an Intel mode, preserves FFmpeg’s diagnostics and publishes the new quality and encoder state on success. [Selection policy](select.vive) · [FFmpeg binding](rate_adapter.h)

The probe compares decisions, error codes, mutations and ordered logs with the pinned FFmpeg selector. It exercises all five codecs under the two SDK capability configurations. On a Quick Sync build it also calls FFmpeg’s video parameter initializer, compares the resulting codec parameters and substitutes an accepting SDK query at the device boundary. Use an unmodified, configured FFmpeg 8.1.1 build and an SDK include directory containing `mfxvideo.h`.

```sh
python3 ports/ffmpeg/qsv/rate_control/build.py "$OUT/link"
python3 ports/ffmpeg/qsv/rate_control/check.py "$STOCK" "$OUT/link" --sdk "$VPL/include/vpl"
```

The combined build selects the provider with `--enable-libvive-qsv-rate`. Its caller is present when FFmpeg builds a Quick Sync encoder.
