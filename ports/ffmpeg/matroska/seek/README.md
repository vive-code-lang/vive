# Matroska cue seeking

FFmpeg 8.1.1 built with `--enable-libvive-mkvseek` uses Vive to find the preceding or following entry in the selected stream's Matroska index. The checked binary search orders signed timestamps and borrows native entries one at a time.

Vive sizes a buffered finite CuePoint, iterates its track positions and returns the last recognized element offset used for resynchronization. The native adapter peeks before consuming the bytes. Unknown extension fields, split AVIO windows, malformed data and allocator failures follow FFmpeg's nested parser, preserving its diagnostics and cursor behavior. Vive clamps the requested time to the first timestamp, searches again after rewinding to the final indexed Cluster, and pumps more Clusters until it finds an interior entry or reaches an error or EOF. The host owns AVIO positioning, Cluster parsing, allocation of native index entries and registration with AVStream. [Cue fields](cues.vive) · [Index growth](grow.vive) · [Buffered input](mkv_cue_adapter.h)

A search that encounters a discarded entry or needs to walk past a non-key entry uses FFmpeg's general index routine. FFprobe's existing `-read_intervals` and FFmpeg's input `-ss` reach the registered callback. [Index search](index.vive) · [Native boundary](mkv_seek_adapter.h) · [FFmpeg patch](registered.patch)

The standalone `vive_mkv_seek_packet` takes borrowed file bytes, a physical Matroska track number and a decimal timestamp in seconds. It uses the recovered EBML reader to resolve the track's CueClusterPosition, then uses the packet reader to return a file position, payload window and PTS. Its supported profile is a complete, unlaced packet on an indexed PCM16 track with zero CodecDelay. It admits an interior cue and an exact final positive cue. Queries that need to grow an index use the registered libavformat path. [Recovered cue and decimal-time parser](../seek.vive) · [Borrowed packet seek](mapped.vive) · [C ABI](mkv_seek.h)

The retained Linux comparison used two independently generated files and two PCM tracks. One file carries Cues before its first Cluster. The other points to trailing Cues through a SeekHead. The tracks have different cue spacing. At 175 ms, backward seek lands at 100 ms for track 3 and 0 ms for track 9; forward seek lands at 200 ms for both. The standalone lookup matched stock's physical position, PTS and packet payload at all 28 track/time/file combinations, including the final cue. [Recorded results](results.json)

Stock and checked libavformat matched all 112 public seek calls. FFprobe matched all 28 single intervals and four multi-interval sequences that seek backwards and forwards on an open file. Four FFmpeg stream-copy clips each matched 960 bytes. Changing only the direction branch in Vive moved the first packet of the 175 ms FFprobe interval from 100 ms to 200 ms. `matroskadec.o` imports `vive_mkv_seek_index` in the checked build. The original caller has no Vive imports. [Comparison driver](check.py) · [Public libavformat client](packets.c)

The recovered cue parser was an uncommitted file in the `fa454ac8` handoff. The later archive based on `074e5093` preserved the same bytes. The earlier independent stock corpus contained two 151-packet Opus files. Those observations remain separate from the PCM comparisons above.

Follow [source and compiler setup](../../upstream/README.md#prepare-the-source-and-compiler)
to set `ARCHIVE`. Run the isolated provider build from the repository root.

```sh
OUT=$(mktemp -d)
NATIVEC="$PWD/core/.lake/build/bin/nativeC"
RUNTIME="$PWD/core/runtime"
for mode in stock vive; do
    python3 ports/ffmpeg/matroska/seek/native_build.py --mode "$mode" --out "$OUT" \
        --archive "$ARCHIVE" --native-c "$NATIVEC" --runtime "$RUNTIME" --cc clang
done
python3 ports/ffmpeg/matroska/seek/check.py --stock "$OUT/stock" --checked "$OUT/vive" \
    --work "$OUT/check" --report "$OUT/result.json" --native-c "$NATIVEC" --runtime "$RUNTIME" --cc clang
```

The release used Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` and FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. No seek throughput was measured.

The [muxed-file comparison](mux_check.py) exercises two-track PCM and FLAC, front and trailing Cues, explicit block ordinals, and files muxed to a pipe without a cue table. It tests public FFmpeg/FFprobe seeks, verifies stored coordinates against the source file, and changes cue timestamps and the growth policy separately to expose each registered path. The [historical study](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/matroska/seek) retains its original source and receipts.
