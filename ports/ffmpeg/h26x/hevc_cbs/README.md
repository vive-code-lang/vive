# HEVC coded-bitstream units

[units.vive](units.vive) dispatches FFmpeg's HEVC unit reader and writer,
installs parameter sets, retains compressed slice data, decides which pictures
to discard, and releases references on flush or close. A failed slice-data
reference leaves the parsed length available. A failed parameter-set
acquisition preserves the previous active set.

The native adapter binds the checked procedure to FFmpeg's typed parameter
arrays, per-field syntax callbacks, bit cursors and reference-counting API.
Codec registration supplies structure sizes, member offsets and the SEI
message-list finalizer. HVCC/Annex B splitting and field-level syntax are
separate providers.

Layered parameter sets can be decoded. Other enhancement-layer units keep
their encoded bytes and original position, so edits on the base layer preserve
additional decoded views. The generic SEI and timestamp APIs skip units with
no decoded content when inspecting their fields.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.hevc_cbs.build /tmp/hevc-cbs/link
python3 ports/ffmpeg/h26x/hevc_cbs/check.py "$STOCK_BUILD" "$CHECKED_BUILD" "$FATE_SAMPLES"
python3 ports/ffmpeg/h26x/hevc_cbs/check_layers.py "$STOCK_BUILD" "$CORRECTED_NATIVE" "$CHECKED_BUILD" "$FATE_SAMPLES"
python3 ports/ffmpeg/h26x/hevc_cbs/conformance.py "$CORRECTED_NATIVE" "$CHECKED_BUILD" "$FATE_SAMPLES" /tmp/hevc-conformance
```

Enable the HEVC raw demuxer/muxer, decoder, parser, `hevc_metadata`,
`trace_headers`, rawvideo and framecrc in both builds. Add
`--enable-libvive-hevc-cbs` in the checked build. The checker compares
registered callbacks on real units, incomplete syntax, short writes and
refused references. It also compares metadata rewrites, header traces and
three upstream frame references.

The layer check exercises `dts2pts` and both views in the four upstream
multiview references. The complete conformance run writes each stream through
the registered metadata filter, compares output and diagnostics, then decodes
the edited streams with the upstream FATE recipes. It reports native refusals
and any native rewrites that also differ from the original frame reference.
Enable `dts2pts` and the `setpts` filter for these checks.
