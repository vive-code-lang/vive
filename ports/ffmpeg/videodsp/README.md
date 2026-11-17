# Video edge replication

FFmpeg's motion-compensated codecs ask `VideoDSPContext` for a rectangle that may extend outside a reference picture. [edge.vive](edge.vive) clips the source window, borrows only the original samples it needs, and fills the complete requested rectangle by repeating boundary samples. Source and destination row strides may be positive or negative. Eight-bit samples occupy one byte; higher depths copy both native-endian bytes.

The registered feature uses the same workers for `ff_emulated_edge_mc_8` and for the byte and word callbacks in `ff_videodsp_init`. The native adapter handles FFmpeg's convention of passing the nominal block pointer, which may point outside the picture. The architecture-specific prefetch callback is independent of pixel copying.

Use the pinned FFmpeg 8.1.1 archive in `ARCHIVE` and a scratch directory in `OUT`.

```sh
P=ports/ffmpeg/videodsp
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
```

The comparison checks every output byte and its padding against stock, including reversed rows, empty pictures, single-pixel edges, corners, and motion vectors far outside the coded picture. When the FATE samples are available, run the configured codec conformance targets with `SAMPLES` set to that directory.
