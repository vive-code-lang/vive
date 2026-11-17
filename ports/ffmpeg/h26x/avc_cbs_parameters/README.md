# AVC parameter-set syntax

[sets.vive](sets.vive) reads and writes the H.264 sequence parameter set, its
extension and the picture parameter set. The two directions share the scaling
lists, slice-group maps, profile rules and inferred fields. [vui.vive](vui.vive)
handles video usability information, HRD parameters and the reorder limits for
constrained profiles. [fields.vive](fields.vive) defines the wire encodings and
inclusive ranges. FFmpeg holds the typed fields, references, trace callbacks
and bit cursors.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_cbs_parameters.build /tmp/avc-parameters/link
python3 ports/ffmpeg/h26x/avc_cbs_parameters/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Configure both builds with the H.264 parser, decoder, demuxer and muxer,
`h264_metadata`, `trace_headers`, `rawvideo` and `framecrc`. Enable
`--enable-libvive-avc-cbs-parameters` in the Surface build. The checker
compares typed fields, field traces, error diagnostics and output bytes,
including inferred-field mismatches, narrow output buffers, truncation and an
allocation failure inside a picture parameter set. It changes colour metadata
in two conformance streams and checks the decoded results against FFmpeg's
upstream frame references.
