# HEVC NAL field syntax

[syntax.vive](syntax.vive) reads and writes the HEVC NAL header, checks the
RBSP stop bit and byte alignment, and retains arbitrary extension bits.
Access-unit delimiters, filler units and prefix/suffix SEI units reuse that
header and alignment logic. The SEI message list and each codec-specific
message have their own readers and writers.

The FFmpeg adapter binds named fields to the existing CBS trace and bit
cursor API. Each accepted field updates the original structure immediately.
Looking ahead to find the end of an extension leaves its length available
even when the subsequent allocation fails.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.hevc_cbs_rbsp.build /tmp/hevc-rbsp/link
python3 ports/ffmpeg/h26x/hevc_cbs_rbsp/check.py "$STOCK_BUILD" "$CHECKED_BUILD" "$FATE_SAMPLES"
```

Build both sides with the [HEVC unit check's codec and muxer options](../hevc_cbs/README.md)
and enable `--enable-libvive-hevc-cbs-rbsp` in the checked build. The
direct tests compare cursor positions, bytes, typed fields, failure results
and trace records. The registered tests exercise metadata rewrites and
decoded FATE pictures.
