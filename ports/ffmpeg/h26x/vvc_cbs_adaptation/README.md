# VVC adaptation parameter sets

[adaptation.vive](adaptation.vive) implements both directions of the prefix
and suffix APS grammar. It covers adaptive loop filters for luma, chroma and
both cross-component channels, luma mapping with chroma scaling, and all 28
scaling-list IDs. Scaling coefficients are visited in diagonal scan order,
including the omitted quadrant of the two largest lists. The grammar also
handles reserved APS types and extension bits.

[fields.vive](fields.vive) describes each field's encoding and signed range.
FFmpeg provides its typed records and its existing header, extension and RBSP
trailing-bit services. The compatible Surface services can be enabled separately.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_adaptation.build /tmp/vvc-aps/link
python3 ports/ffmpeg/h26x/vvc_cbs_adaptation/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable `vvc_metadata`, `trace_headers`, and the VVC raw demuxer, muxer,
parser and decoder. The Surface build adds `--enable-libvive-vvc-cbs-adaptation`.
The checker compares every APS type in both NAL directions, inferred fields,
signed coefficient extremes, malformed LMCS bins and truncated streams. The
registered tests cover three files with real ALF, LMCS and scaling lists.
