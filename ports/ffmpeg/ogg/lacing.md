# Shared Ogg lacing

An Ogg page describes its payload with up to 255 one-byte lengths. A length of 255 continues the packet.

A shorter length ends it, including a zero after a payload whose size is a multiple of 255. The page granule belongs to the last packet that ends on the page, even when a later packet starts there and finishes on another page.

The checked scanner measures the page body, records the index after its final packet terminator and returns one packet piece at a time. The standalone FLAC reader and FFmpeg's registered Ogg demuxer borrow the same representation. The registered demuxer uses the piece result when joining a continued packet or dropping a continuation whose prefix is unavailable. It remembers the final terminator after CRC acceptance so it can assign the page granule without rescanning the remaining laces after every packet. FFmpeg still handles AVIO buffering, CRCs, resynchronization, stream replacement and packet allocation. [Checked scanner](lacing.vive) · [Standalone physical page](page.vive) · [Registered Ogg reader](lacing.patch)

One multiplexed Ogg file contained three audio tracks and 24 packets. FFprobe reported identical stream and packet fields for stock and Vive on the file and on stdin. FFmpeg extracted and decoded each track separately. The byte counts below are per transport. [Registered results](lacing-results.json) · [Comparison runner](lacing_check.py)

| Track | Encoded bytes copied | Decoded S16LE bytes |
| --- | ---: | ---: |
| FLAC | 39,013 | 38,400 |
| Vorbis | 13,455 | 38,400 |
| Opus | 4,010 | 36,476 |

The full lacing comparison covered 14 file/pipe runs with 104 packet observations, 227,368 stream-copy bytes and 422,392 decoded bytes. The existing registered Opus comparison passed all 78 runs with common lacing enabled. The standalone FLAC comparison passed 26 file/pipe traces and retained packet publication before EOF.

Follow [source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)
to set `ARCHIVE`. Run the isolated provider build from the repository root.

```sh
OUT=$(mktemp -d)
NATIVEC="$PWD/core/.lake/build/bin/nativeC"
RUNTIME="$PWD/core/runtime"
for mode in stock vive; do
    python3 ports/ffmpeg/ogg/registered_build.py --lacing --mode "$mode" --out "$OUT" \
        --archive "$ARCHIVE" --native-c "$NATIVEC" --runtime "$RUNTIME" --cc clang
done
python3 ports/ffmpeg/ogg/lacing_check.py --stock "$OUT/stock" --checked "$OUT/vive" \
    --native-c "$NATIVEC" --runtime "$RUNTIME" --mutation-dir "$OUT/mutant" --cc clang \
    --report "$OUT/comparison.json"
```

Use a fresh output root when selecting a different configure profile. The reference was FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Core at `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. The transferred Opus inputs are optional for a local replay.
