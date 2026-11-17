# HEVC frame output

[Frame output](output.vive) orders SEI attachment, timecode publication, HDR buffer transfer, grain synthesis, hardware completion and picture-hash handling. The adapter calls FFmpeg’s frame and metadata APIs, grain services and hardware interface. The decoded-picture hash flag clears when a frame finishes. A failed hardware frame or a fatal checksum error leaves that flag for the caller.

[Picture hashing](hash.vive) hashes the active bytes of each coded plane using the shared [Surface MD5 implementation](../../../../core/std/md5.vive). The row stride may be negative. The digest excludes row padding and normalizes high-depth samples to little endian.

Build stock and registered FFmpeg 8.1.1 tools, then run the independent plane check.

```sh
P=ports/ffmpeg/h26x/hevc_frame_output
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$P" "$P/check.c" \
   "$OUT/link/libvive_hevc_frame_output.a" "$OUT/stock/libavutil/libavutil.a" -lm -o "$OUT/check"
"$OUT/check"
```

The plane check compares padded and inverted rows, both byte orders and deliberately mismatching digests with FFmpeg’s public MD5 API. Run the configured HEVC FATE cases against the registered binary for public decoder and metadata coverage. To observe hash diagnostics, use `-loglevel debug -err_detect crccheck+explode` on a stream containing decoded-picture-hash SEI.

Run `check_frame.py --stock STOCK --checked CHECKED --samples SAMPLES` to compare metadata ownership, allocator refusals, timecode strings, Dolby Vision transfers, grain selection and hardware completion errors. It also compares both upstream HDR metadata references and the complete frame records from HDR10+, HDR Vivid and Dolby Vision streams.

`check_verify.py --stock STOCK --checked CHECKED STREAM...` compares private picture-hash statuses and diagnostics. It locates the MD5 SEI in each supplied elementary stream, corrupts the digest, and compares the decoder's frame output and exit status in ordinary and strict checksum modes.
