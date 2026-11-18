# AFGS1 film grain

FFmpeg’s HEVC and VVC decoders receive AOM Film Grain Synthesis 1 parameter sets in registered T.35 messages. A packet can replace up to eight sets. Its first fully transmitted set can supply scaling curves to later sets in that packet. The frame keeps a new reference to each attached set, so the decoder can replace its own references while a caller still holds a frame.

[sets.vive](sets.vive) handles the header, geometry, colour signalling, autoregression coefficients, buffer lifetime and attachment order. [scaling.vive](scaling.vive) reads explicit points and reconstructs predicted curves. [apply.vive](apply.vive) selects native-endian planar YUV and grayscale layouts from the FFmpeg pixel descriptor, copies unchanged planes and dispatches the 8-bit or high-depth synthesis worker. Enable `--enable-libvive-aom-grain` alongside `--enable-libvive-afgs1` to run [grain-field generation, curve interpolation and frame reconstruction](../aom_grain/) in Surface. FFmpeg supplies the AVBuffer and AVFrame APIs. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/aom_film_grain.c)

Run from the repository root with the FFmpeg 8.1.1 archive. Supply HEVC elementary streams from the FATE suite to exercise the decoder as well as the public helper calls.

```sh
python3 ports/ffmpeg/h26x/afgs1/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/afgs1/build.py vive  --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/afgs1/check.py "$build/stock" "$build/vive" \
  "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" \
  "$samples/hevc-conformance/WP_A_MAIN10_Toshiba_3.bit"
```

The comparison observes each decoder call and its retained sets before and after allocation failures. For the stream checks, it injects a registered AFGS1 message, compares reported metadata and decoded frame checksums, and verifies that switching off synthesis changes the output.
