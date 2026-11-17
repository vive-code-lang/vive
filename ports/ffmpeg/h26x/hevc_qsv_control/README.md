# HEVC Quick Sync controls

Surface selects the encoder plugin, initializes the shared Quick Sync session and reconstructs a missing VPS. If reconstruction fails after a successful open, it closes the session. Per frame, Surface checks the runtime version and metadata flags, orders mastering primaries as green, blue and red, converts rational coordinates and luminance with the caller’s rounding mode, and limits content-light levels to their unsigned 16-bit representation. [Surface controls](control.vive)

The adapter reads FFmpeg frame side data, allocates Intel extension structures and appends them to the encoder control. A content-light allocation failure leaves an already appended mastering block with the caller. FFmpeg’s common Quick Sync code owns SDK sessions and submits frames to the device. Enable the provider in an HEVC Quick Sync build with `--enable-libvive-hevc-qsv-control`. [FFmpeg adapter](qsv_control_adapter.h) · [Registration](ffmpeg.patch)

The differential test uses a built, unmodified FFmpeg 8.1.1 and the Intel SDK headers. It compares extension bytes, append order, allocation failures, floating-point exception flags in four rounding modes, plugin strings and session cleanup. The test supplies the open, VPS reconstruction and close results at the SDK boundary. It can run on a machine without a render device.

```sh
python3 ports/ffmpeg/h26x/hevc_qsv_control/build.py "$OUT/link"
python3 ports/ffmpeg/h26x/hevc_qsv_control/check.py "$STOCK" "$OUT/link" --sdk "$VPL/include/vpl"
```

To exercise the registered encoder, apply `ffmpeg.patch` in the pinned source tree and configure a separate build with the installed oneVPL SDK on the pkg-config path.

```sh
"$FFMPEG_SOURCE/configure" --enable-libvpl --enable-encoder=hevc_qsv \
    --enable-libvive-hevc-qsv-control --extra-cflags="-I$OUT/link" --extra-ldflags="-L$OUT/link"
make ffmpeg
./ffmpeg -hide_banner -encoders
```
