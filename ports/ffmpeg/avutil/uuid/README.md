# FFmpeg UUIDs

The Surface codec reads the 36-byte representation and the case-insensitive
URN prefix. FFmpeg skips the four separator positions when parsing a fixed
range. A rejected digit leaves the bytes from preceding pairs in the caller's
destination. Formatting emits lowercase hex, hyphens, and a final NUL.

The C adapter measures C strings and passes overlapping input and output as
one writable span plus disjoint read spans. FFmpeg's MXF demuxer formats
identification metadata with this provider. The IMF composition parser reads
URN identifiers through it.

Run `make fate-uuid` in the configured FFmpeg build. Compare the public
buffer histories and the format tags from an MXF file across builds with this command.

```sh
python3 ports/ffmpeg/avutil/uuid/check.py --stock "$B/stock" --vive "$B/vive" \
  --library "$B/link/libvive_uuid.a" --work "$B/uuid-check" --mxf "$B/sample.mxf"
```
