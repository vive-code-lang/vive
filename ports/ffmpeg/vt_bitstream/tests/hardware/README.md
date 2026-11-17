# VideoToolbox decoder comparison

Build matching FFmpeg 8.1.1 binaries on macOS with `--enable-videotoolbox`.
Enable the decoder, parser, input demuxer and corresponding hardware accelerator
in both builds. For example, `--enable-hwaccel=h264_videotoolbox` selects AVC.

```sh
python3 ports/ffmpeg/vt_bitstream/tests/hardware/check.py "$stock" "$checked" \
  "$samples/h264-conformance/BA1_Sony_D.jsv" \
  "$samples/h264-conformance/CABREF3_Sand_D.264"
```

The client requests a VideoToolbox frame and reads the hardware-acceleration
property of the active decompression session. It downloads each emitted frame
and compares its active pixel bytes, timestamps, picture type and color
metadata with stock. The report distinguishes completed hardware decodes from
streams the two builds refuse or only partially decode.
