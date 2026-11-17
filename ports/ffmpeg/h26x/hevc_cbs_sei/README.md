# HEVC coded-bitstream SEI payloads

HEVC supplemental enhancement information (SEI) carries metadata alongside
coded pictures. FFmpeg calls the same Surface procedure to read and write each
of its 11 HEVC-specific payload types. [Timing](timing.vive) covers buffering
periods, picture timing and time code. [Appearance](appearance.vive) covers
film grain, pan-scan rectangles, recovery points, orientation and alpha.
[References](references.vive) covers active parameter sets, decoded-picture
hashes and 3D reference displays.

[Field declarations](fields.vive) supply bit widths, numeric encodings,
inclusive ranges and inferred values. FFmpeg supplies the typed payloads,
parameter-set references, bit cursors and trace callbacks. Generic SEI
framing handles message sizes and extensions around these payloads.

Two corrections also apply to the original native implementation. A picture
can have 600 decoding units, so its last unit index must be at most 599.
The [picture-timing correction](native-timing-count.patch) prevents a read or
write past the last array element. A 3D reference display can carry a
32-bit mantissa. The [private CBS representation](native-display-width.patch)
preserves every bit when a bitstream filter rewrites that message. The
separately exposed libavutil frame-side-data structure uses eight-bit fields.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.hevc_cbs_sei.build /tmp/hevc-sei/link
python3 ports/ffmpeg/h26x/hevc_cbs_sei/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use the port's registered build with `--enable-libvive-hevc-cbs-sei`, HEVC
decode/demux/mux, `framecrc`, `hevc_metadata` and `trace_headers`. The checker
compares descriptor input, output, traces, cursor movement, partial failures
and parameter-set changes. Each payload also round-trips through the public
CBS fragment reader and writer. The checker then rewrites and decodes the HRD
conformance stream. The count and mantissa cases have independent wire expectations and
a corrected native control.
