# HEVC coded-bitstream parameter syntax

FFmpeg’s HEVC coded-bitstream reader and writer use the same Surface procedures
for video, sequence and picture parameter sets. The slice reader and writer also
use the short-term reference picture set procedure when a slice carries its own
reference set.

- [parameters.vive](parameters.vive) orders the VPS, SPS and PPS fields, resolves
  active parameter sets, and handles unsupported 3D extension syntax.
- [timing.vive](timing.vive) handles profile compatibility, HRD buffering and VUI
  display and timing information.
- [references.vive](references.vive) handles scaling lists and explicit or
  predicted reference picture sets. Translation preserves picture order, so the
  same two stored lists can be traversed in either direction to infer signed POC
  steps without constructing temporary pictures.
- [extensions.vive](extensions.vive) handles range, multilayer and screen-content
  extensions, including palettes and colour-mapping octants.

[fields.vive](fields.vive) supplies fixed-width and Golomb field operations and
checks inferred fields on write. [The member list](hevc_ps_members.inc) maps
field names to FFmpeg’s own declared types, strides and trace labels. The ABI
adapter calls the CBS bit cursor, logging and layout interfaces. NAL headers,
RBSP termination and extension data use the shared syntax callbacks.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.hevc_cbs_ps.build /tmp/hevc-cbs-ps/link
python3 ports/ffmpeg/h26x/hevc_cbs_ps/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES" --all-samples
```

Configure both builds with the HEVC parser, decoder, raw demuxer and muxer,
`hevc_metadata`, `trace_headers`, and `framecrc`. Enable `--enable-libvive-hevc-cbs-ps`
in the Surface build. The checker compares truncated fields, writer refusals,
and complete synthetic HRD, RPS, scaling, palette and colour-mapping records.
Five edited streams must decode to the published FATE frame checksums. The
edited reference changes only the sample aspect ratio explicitly set by the
filter. `--all-samples` also compares complete stock and Surface metadata
rewrites for the installed HEVC conformance corpus.

For a build that also enables the HEVC layer and delimiter corrections, pass
`--rewrite-reference "$CORRECTED_NATIVE"` with `--all-samples`. This compares
complete streams with the equivalent native build while keeping the original
FFmpeg control for the direct syntax cases.
