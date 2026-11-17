# FFV1 and Snow range coding

[arithmetic.vive](arithmetic.vive) subdivides the binary range, renormalizes it, handles deferred output bytes and carry, and terminates each stream. The decoder counts virtual zero bytes after the end pointer. [probability.vive](probability.vive) builds both transition tables. The freestanding FFV1 v3 codec uses the same table builder and interval partition while retaining its own packet-level truncation policy.

The FFmpeg adapter projects the live `RangeCoder` register and pointer state into Surface. FFV1 and the Snow encoder use this primitive for individual coding decisions. The [Surface Snow decoder](../snow_decoder/entropy.vive) reads signed symbols and runs with its own packet overread rules and the shared probability table. Its test compares bytes, cursor positions, probability updates and register state with the original implementation, including zero-length logical input and pending encoder carries.

```sh
P=ports/ffmpeg/range_coder
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/check.py" "$OUT/stock" "$OUT/src-vive" --link "$OUT/link"
```
