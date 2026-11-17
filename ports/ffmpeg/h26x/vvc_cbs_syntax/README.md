# VVC NAL and profile syntax

[syntax.vive](syntax.vive) handles both directions of the H.266 NAL header,
RBSP trailing bits, byte alignment, profile and tier fields, and extension-data
bits. It implements the operating-point, decoder-capability and delimiter NAL
grammars. The standalone picture-header and SEI NALs call the picture-field and
message-list services for their payloads.

[constraints.vive](constraints.vive) reads or writes the general constraint
flags. [fields.vive](fields.vive) declares the bit widths, ranges and coding
for named fields. The adapter projects the FFmpeg structure members and calls
the shared CBS scalar bitstream interface, preserving trace names and partial
read or write state.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_syntax.build /tmp/vvc-syntax/link
python3 ports/ffmpeg/h26x/vvc_cbs_syntax/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use a VVC-enabled build with its parser, decoder, raw demuxer/muxer, metadata
filter and `trace_headers`. Enable `--enable-libvive-vvc-cbs-syntax` for the
Surface build. The direct probes exercise every 16-bit header, truncated fields,
inference on read and write, profile sublayers, both bit alignments, and refused
extension allocation. The registered paths read and rewrite seven VVC streams,
compare field traces and insert real access-unit delimiters.
