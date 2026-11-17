# RealAudio 28.8

The registered `real_288` decoder reads 32 excitation vectors from a 38-byte
packet and writes 160 mono binary32 samples. Surface predicts the gain and
excitation, synthesizes speech through the shared CELP filter, and updates both
backward predictors every eighth vector. The adapter sets the audio format,
owns decoder storage and obtains the output frame. The gain, codebook, window
and bandwidth tables come from FFmpeg 8.1.1 `libavcodec/ra288.h`, copyright
2003 The FFmpeg project, under LGPL 2.1 or later.

Run from the Vive root with the pinned FFmpeg archive and FATE sample tree.

```sh
python3 ports/ffmpeg/realaudio/ra288/build.py stock --out "$BUILD" --archive "$FFMPEG_ARCHIVE" --cc clang
python3 ports/ffmpeg/realaudio/ra288/build.py vive --out "$BUILD" --archive "$FFMPEG_ARCHIVE" --cc clang
python3 ports/ffmpeg/realaudio/ra288/check.py --out "$BUILD" --samples "$FATE_SAMPLES" --report "$BUILD/check.json"
```

The check runs `fate-ra-288` on both binaries and compares their raw binary32
PCM for the `.rm` and two `.ra` files. The two `.ra` containers carry the same
audio packets. A public AVCodec client exercises every codebook entry, all four
floating-point rounding modes, coalesced packets, flush and replay, invalid
block alignment and frame allocation failure. Configure measures the native
CELP arithmetic used by the build.
