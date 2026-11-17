# SEI message editing

[messages.vive](messages.vive) manages the supplementary enhancement
information (SEI) messages carried alongside AVC, HEVC and VVC pictures. It
resolves codec-specific payload types before common types, selects an existing
decoded SEI unit or inserts one at a picture boundary, retains payloads, and
iterates and removes messages across the access unit. The FFmpeg adapter
supplies each codec's typed NAL layout, payload size, syntax callbacks and
reference-counted allocations.

The [native corrections](native-message-ownership.patch) apply the same
ownership and placement fixes in the pinned FFmpeg implementation. Reusing a
compacted slot clears stale aliases before acquiring a new payload. A failed
content allocation removes the incomplete unit, and editing preserves
undecomposed NALs. A prefix precedes every VCL unit, including an AVC IDR
slice. A suffix follows the last one. Removing the final message from an SEI
NAL removes that NAL. The original writer emitted six or seven bytes that its
own reader rejected.

```sh
PYTHONPATH=ports/ffmpeg python3 -m cbs.sei_messages.build /tmp/cbs-sei/link
python3 ports/ffmpeg/cbs/sei_messages/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
python3 ports/ffmpeg/cbs/sei_messages/ownership_asan.py "$STOCK_BUILD" "$SURFACE_BUILD"
```

Enable AVC, HEVC and VVC parsers, decoders, elementary-stream demuxers and
muxers, their metadata filters, and framecrc in both FFmpeg builds. The Surface
build also uses `--enable-libvive-cbs-sei-messages`. The checker adds a known
UUID to real pictures, reparses the bytes, removes the messages, reparses the
result, and compares decoded frames. It exercises all five prefix/suffix
combinations, observed allocation refusals, reference finalizers, and real
metadata filter output. The AddressSanitizer reproducer exercises the actual
use-after-free when a surviving message owns an extension and a compacted
slot is reused. It also checks the corrected native and Surface paths.
The separate [SEI syntax provider](../sei_syntax/)
owns coding the payload fields and wire format.
