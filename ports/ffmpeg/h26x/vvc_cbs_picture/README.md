# VVC picture header fields

[picture.vive](picture.vive) reads or writes the fields of both standalone and
embedded picture headers. It selects the PPS, SPS and VPS, then processes the
picture order count, [filtering and output](filters.vive), [partition
constraints](partition.vive), and [motion prediction](motion.vive). The
reference-list and weight-table fields use their codec services. FFmpeg supplies
typed records, bitstream access and trace output through the shared CBS field
interface.

The pinned raw structure lost high bits of the recovery count, POC cycle value
and extension length. A 256-byte picture extension could consequently leave
256 bytes unread. [The corrected structure](native-picture-widths.patch) holds
the full accepted ranges. The checker encodes these values directly from their
bit syntax and verifies the consumed cursor and round trip in both corrected
implementations.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_picture.build /tmp/vvc-picture/link
python3 ports/ffmpeg/h26x/vvc_cbs_picture/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC decoder, parser, raw format and trace filter. The Surface build
adds `--enable-libvive-vvc-cbs-picture`. Five VVC streams cover embedded and
standalone headers, long-term references, and multiple layers. Direct probes
also compare missing parameter sets, truncated fields, inferred values,
signed offsets and extension bytes.
