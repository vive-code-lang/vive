# AVC NAL syntax

[nal.vive](nal.vive) reads and writes NAL headers, checks the permitted type
mask, selects extension diagnostics and consumes the stop bit and byte
alignment. It handles access-unit delimiters, SEI framing, filler bytes and
end markers. FFmpeg supplies the typed bit cursors, trace callbacks and the
SEI message list.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_cbs_syntax.build /tmp/avc-syntax/link
python3 ports/ffmpeg/h26x/avc_cbs_syntax/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable H.264 raw demuxing and muxing, the software decoder and parser,
`h264_metadata`, `trace_headers`, rawvideo encoding and `framecrc` in both
builds. The Surface build enables `--enable-libvive-avc-cbs-syntax`. The
checker compares private cursor and partial-field behavior, registered
auxiliary unit round trips and the upstream AUD conformance frame reference
after a metadata rewrite.
