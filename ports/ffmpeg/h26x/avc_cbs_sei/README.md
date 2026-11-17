# AVC supplemental messages

[timing.vive](timing.vive) handles buffering periods, coded-picture timing and
clock timestamps. A buffering-period message activates its named sequence
parameter set. A timing message can also use the only available set before a
slice activates one. [messages.vive](messages.vive) handles pan-scan rectangles,
recovery points, film grain, frame packing and display orientation.

Both directions follow the same Surface field order. [fields.vive](fields.vive)
specifies fixed-width and Golomb coding, signedness, inclusive ranges and
inferred fields. FFmpeg supplies the registered message structures, the bit
cursors, trace callbacks and typed projections in [avc_sei_members.inc](avc_sei_members.inc).
The generic CBS SEI layer supplies the surrounding payload length, type and
extension bits.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_cbs_sei.build /tmp/avc-cbs-sei/link
python3 ports/ffmpeg/h26x/avc_cbs_sei/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the H.264 parser and decoder, raw H.264 demuxer and muxer, the
`h264_metadata` and `trace_headers` filters, and rawvideo plus the `framecrc`
muxer in both builds. The Surface build uses `--enable-libvive-avc-cbs-sei`.
