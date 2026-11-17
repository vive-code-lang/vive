# HEVC coded-bitstream slice headers

[slice.vive](slice.vive) reads and writes slice-segment addresses, quantization,
filter flags and entry points for tiles and wavefronts.
[references.vive](references.vive) selects the short-term reference set and
reads or writes long-term references. [inter.vive](inter.vive) handles
reference-list modification, prediction weights for both lists and collocated
motion-vector selection. The same Surface procedures drive both directions.
When a field is inferred, a reader assigns it and a writer checks the supplied
value.

FFmpeg supplies its typed header fields, active parameter-set slots, bit cursor
and named scalar field operations. The nested NAL-header, short-term RPS and
byte-alignment operations retain their own registered implementations.

FFmpeg 8.1.1 narrows long-term POC LSBs to eight bits, segment addresses to
sixteen bits, and the chroma offsets in both prediction lists to signed
sixteen-bit values. A metadata rewrite then loses high bits even when the
bitstream field was decoded correctly. The [field-width fix](native-field-width.patch)
gives both implementations room for the decoded values. The checker constructs
wide fields directly in the bitstream and compares the encoded roundtrip on
the original, corrected-native and Surface paths.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.hevc_cbs_slice.build /tmp/hevc-cbs-slice/link
python3 ports/ffmpeg/h26x/hevc_cbs_slice/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES" --all-streams
```

Enable the HEVC parser, decoder, demuxer and muxer, the `hevc_metadata` and
`trace_headers` filters, and `framecrc` in both builds. The Surface build adds
`--enable-libvive-hevc-cbs-slice` and the checked library's include and link
directories. The focused check compares traces, consumed bits, supplied output
capacity, partial headers and parameter-set activation. It also compares
registered metadata edits, decoded frames and upstream FATE references for
dependent slices, 10-bit weighted prediction and long-term references.
For a standalone build, apply `ffmpeg.patch` and `native-field-width.patch` to
the checked source tree. The combined port builder applies both.

For a build that also enables the HEVC layer and delimiter corrections, pass
`--rewrite-reference "$CORRECTED_NATIVE"` with `--all-streams`. This compares
complete streams with the equivalent native build while keeping the original
FFmpeg control for the direct syntax cases.
