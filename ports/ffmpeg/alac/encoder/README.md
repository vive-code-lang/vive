# Apple Lossless encoder

The registered `alac` encoder accepts FFmpeg’s planar 16-bit and 24-bit audio
for one through eight channels. Surface writes the 36-byte cookie and each
packet, including channel groups, stereo decorrelation, adaptive predictors,
Rice residuals and the verbatim retry. The estimated predictor uses the shared
libavcodec LPC service with ALAC’s coefficient precision and shift limits.
FFmpeg supplies AVFrame and AVPacket storage, allocation, logging and the
channel layout tables. [Packet lifecycle](frames.vive) · [Channel groups](groups.vive) · [LPC fit](model.vive)

The combined build enables `--enable-libvive-alac-encode`. To exercise this
encoder separately, use three independent build directories for stock, the
registered Surface encoder, and an instrumented Surface encoder.

```sh
python3 ports/ffmpeg/alac/encoder/build.py stock --out "$BUILD" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/alac/encoder/build.py vive --out "$BUILD" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/alac/encoder/build.py vive --hooks --out "$HOOK_BUILD" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/alac/encoder/check.py --build "$BUILD" --hooks "$HOOK_BUILD/vive" --apple "$APPLE_PACKETS" --report "$BUILD/api.json"
python3 ports/ffmpeg/alac/encoder/short_frames.py --build "$BUILD" --hooks "$HOOK_BUILD/vive" --apple "$APPLE_PACKETS" --report "$BUILD/short.json"
make -C "$BUILD/vive" SAMPLES="$FATE_SAMPLES" TARGET_SAMPLES="$FATE_SAMPLES" fate-alac
```

The public client compares the cookie and compressed packet bytes, observes
the lifetime of retained packets and input frames, and injects allocation
and short-buffer failures. Apple's reference decoder independently checks the
decoded PCM. The short-frame run records stock process failures separately
when that encoder overruns its bit writer. [Public client](api.c) · [Apple decoder driver](../decoder/apple.cpp)

The Surface sources adapt the registered implementation by Mogball in
`da05907be`, `72e6ea73e` and `d2795a6ad`. The stock control is FFmpeg
8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [FFmpeg ALAC encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/alacenc.c)
