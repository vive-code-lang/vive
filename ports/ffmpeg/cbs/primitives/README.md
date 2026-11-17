# Fixed-width coded-bitstream fields

[fields.vive](fields.vive) reads and writes one fixed-width signed or unsigned
field. A short read leaves the cursor and destination intact. An out-of-range
read advances the cursor, traces the decoded value, and preserves the
destination before returning the error. Writes report range errors before
checking capacity.

[trace.vive](trace.vive) renders the observed bit sequence and substitutes
signed array indices into trace paths. The native adapter commits the FFmpeg
cursor, flushes a copy of the writer for a write trace, and delivers FFmpeg's
original diagnostics and callbacks. The MOV muxer's read-only CBS instance
uses the same checked reader under its own symbol prefix.

```sh
PYTHONPATH=ports/ffmpeg python3 -m cbs.primitives.build /tmp/cbs-primitives/link
python3 ports/ffmpeg/cbs/primitives/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Configure both builds with the AVC and IVF demuxers/muxers, the MP4 muxer,
the AVC, AV1 and VP9 parsers, their metadata filters, and `trace_headers`.
Enable `--enable-libvive-cbs-primitives` in the Surface build. The checker
compares the public and MOV-private CBS calls, tests the write-only build
profile, rewrites three real coded streams, and compares a deterministic AV1
encrypted MP4 produced by the subsample writer.
