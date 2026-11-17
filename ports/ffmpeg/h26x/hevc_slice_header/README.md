# HEVC slice-segment headers

The [Surface reader](slice.vive) admits independent and dependent slice segments, selects parameter sets and reference lists, reads prediction and filter options, derives the slice QP and validates byte alignment. It preserves bit positions and already written fields when it reports an error. The decoder’s existing reference-set, POC, weight and entry-offset services keep their usual call sites and can be enabled independently.

Run against a configured FFmpeg 8.1.1 stock build and one or more raw HEVC streams. The optional `--fate-samples` runs every HEVC FATE target configured by that build.

```sh
python3 ports/ffmpeg/h26x/hevc_slice_header/check.py --stock /path/to/stock-build \
  --out /tmp/hevc-slice-header --fate-samples /path/to/fate-suite \
  /path/to/fate-suite/hevc-conformance/WPP_A_ericsson_MAIN10_2.bit
```

The differential parses the real parameter sets and replays each slice in its current decoder state. It compares the original input plus six truncated or corrupted variants, in strict and tolerant configurations, including diagnostics, cursor, partially updated fields, selected reference-set identity and entry offsets. Seven streams on Apple arm64 exercised 9,219 calls, including 4,045 refusals, and yielded 1,034 matching decoded frame records. All 178 configured HEVC FATE cases matched their upstream references with this provider alone and with all 18 providers that replaced functions in the decoder translation unit in the same build.
