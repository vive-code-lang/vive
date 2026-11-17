# VVC reference lists and weighted prediction

[references.vive](references.vive) reads and writes inline or SPS-selected
reference lists. It finds the current VPS layer, counts direct references to
earlier layers, and handles both short- and long-term picture order counts.
[weights.vive](weights.vive) handles picture- and slice-level prediction
weights, including inferred values and signed chroma offsets.

The [native corrections](native-reference-widths.patch) retain three legal
values the pinned FFmpeg structures truncated. The VPS correction limits the
reference search to predecessor layers. In a 64-layer VPS, scanning the whole
row used the first flag from the next layer as a reference of layer zero.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_references.build /tmp/vvc-references/link
python3 ports/ffmpeg/h26x/vvc_cbs_references/check.py "$PRISTINE" "$CORRECTED_NATIVE" "$SURFACE" "$FATE_SAMPLES"
```

Use the matching FFmpeg 8.1.1 builds with the VVC parser, decoder, raw
demuxer and muxer, `vvc_metadata`, `trace_headers`, `scale`, `framecrc` and
the rawvideo encoder. Apply the native corrections to the reference and
Surface builds, then enable `--enable-libvive-vvc-cbs-references` in the
Surface build. The checker compares bit cursors, inferred fields, rejected
reads and writes, output bytes and traces. It rewrites all 32 upstream VVC
FATE streams through the registered metadata filter before decoding them
against their original frame references.
