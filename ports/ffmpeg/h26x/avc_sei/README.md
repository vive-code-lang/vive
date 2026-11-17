# H.264 supplemental enhancement information

FFmpeg’s H.264 parser and software decoder call the same four libavcodec entry points for SEI messages. With `--enable-libvive-avc-sei`, [messages.vive](messages.vive) reads the message type and size, dispatches AVC payloads, preserves missing-SPS errors across later messages, and manages recovery points, CPB schedules, green metadata, stereo arrangement and reset. [timing.vive](timing.vive) decodes the saved picture timing after the active SPS is known. It handles full and partial timestamps, clock masks, drop-frame history and time offsets.

The native adapter exposes FFmpeg’s bitreader, parameter sets, logging, struct fields, shared H.264/H.265 payload decoder and C string results. The checked module uses the same public and internal caller interfaces as stock. [Adapter](avc_sei_adapter.h) · [FFmpeg 8.1.1 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_sei.c)

From the repository root, set `archive` to the pinned FFmpeg codeload archive and `samples` to the upstream FATE sample directory.

```sh
provider=ports/ffmpeg/h26x/avc_sei
out=/tmp/vive-avc-sei
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
  make -C "$out/$mode" SAMPLES="$samples" fate-h264-timecode
done
python3 "$provider/check.py" "$out/stock" "$out/vive" ports/ffmpeg/h264_pred_streams/*.h264 "$samples/h264/crew_cif_timecode-2.h264"
```

The differential checks return codes, successive public SEI field values, truncated packets, partial and full timecodes and retained state. Each source stream is also decoded with an added SEI NAL. The runner compares exact frame checksums and frame metadata and checks that inserted user data reaches the decoder output.
