# AVC coded-bitstream slices

[slice.vive](slice.vive) reads and writes H.264 slice headers. It selects the
active picture and sequence parameter sets, interprets auxiliary pictures,
and handles field and picture order, reference lists, prediction weights,
decoded-picture marking, deblocking, slice groups and CABAC alignment.
[fields.vive](fields.vive) supplies the signed and unsigned field encodings.
The native adapter projects FFmpeg's typed structures and bit cursors.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_cbs_slice.build /tmp/avc-slice/link
python3 ports/ffmpeg/h26x/avc_cbs_slice/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the H.264 demuxer, parser, decoder and muxer, `h264_metadata`,
`trace_headers`, `rawvideo` and `framecrc` in both builds. The checked build
also needs `--enable-libvive-avc-cbs-slice`. The checker compares successful
and truncated header reads, rewritten bits and active-set changes. It covers
auxiliary slices, both prediction lists, the marking-operation limit and real
CABAC and macroblock-adaptive field/frame conformance streams.
