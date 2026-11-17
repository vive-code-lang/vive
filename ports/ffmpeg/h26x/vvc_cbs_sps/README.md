# VVC sequence parameter sets

[sps.vive](sps.vive) reads and writes the H.266 sequence parameter set through
the registered CBS callbacks. It decodes subpicture geometry and conformance
windows, transform and prediction constraints, quantization tables, reference
picture lists, and the sequence's timing and extension flags. The same procedure
checks inferred values on write. A stream that omits VPS 0 gets its default
video parameter set as soon as the SPS identifies it, including when a later
field is truncated.

[fields.vive](fields.vive) and the [member table](vvc_sps_members.inc) bind
syntax fields and their trace labels to FFmpeg's typed records. Profile, DPB,
reference-list, VUI, timing and extension syntax use the existing CBS child
interfaces. Their implementations can be selected independently.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_sps.build /tmp/vvc-sps/link
python3 ports/ffmpeg/h26x/vvc_cbs_sps/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use a build with the VVC parser, raw demuxer and muxer, decoder, metadata filter
and frame-CRC support. Enable `--enable-libvive-vvc-cbs-sps` for Surface. The
checker compares populated fields, partial reads and writes, malformed writer
input, allocation refusal and default-VPS lifetime. It also rewrites complete
VVC streams and decodes the edited output against FFmpeg's FATE references.
