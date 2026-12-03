# Matroska muxer

The parallel recode command writes its MPEG-4 Part 2 and PCM tracks directly from checked Vive. It works with a named output file or a pipe. The codec, input demuxer, packet storage and AVIO handles still come from FFmpeg 8.1.1. [Command and admitted input profile](../recode/av/) · [Matroska specification](https://www.rfc-editor.org/rfc/rfc9559.html) · [EBML specification](https://www.rfc-editor.org/rfc/rfc8794.html)

The wire code writes the EBML document, Segment Info, both Tracks, codec-private data, Clusters and SimpleBlocks. The scheduler chooses a queued packet by DTS, writes its PTS relative to the Cluster timestamp, drains delayed packets and finalizes the Segment. Seekable files get exact Cluster and Segment lengths and final Duration. On pipes those lengths remain unknown, and the header includes Duration only when the selected input metadata supplies an estimate. [Header](header.vive) · [Blocks and lacing](block.vive) · [Scheduling and timestamps](policy.vive)

`MkvQueuedPacket` holds both the native packet and the exact `MkvWriter` that dequeued it. Emission and discard are the two ways to get that writer back. The C adapter issues a one-use ticket for the synchronous call, keeps it on the calling thread and retires the writer on either exit from finalization. It moves packet references into per-stream queues and copies the original compressed bytes to AVIO. The checker requires an explicit grant to call the module's foreign primitives. Their native pointer and disposal behavior belongs to the trusted adapter. [Checked session](session.vive) · [Native transport](adapter.c) · [Interpreter proof for packing and unpacking a writer and packet](../../../core/design/protocol-obligations/PacketReceipt.lean)

The live command writes each packet as a separate SimpleBlock. The block encoder also supports Xiph, fixed and EBML lacing for 2–256 frames. The current command profile uses one video track and one mono 48 kHz little-endian PCM track. General metadata, CRCs and additional codec tracks are separate parts of the FFmpeg port.

Seekable output starts the Segment with a SeekHead. Every nonnegative video keyframe contributes a CuePoint with both its Cluster position in the Segment and its Block position in that Cluster. At finalization the writer emits the Cues after the last Cluster, fills the SeekHead and restores the end position. The native adapter holds encoded CuePoints in 4 KiB chunks until finalization. A pipe never allocates a cue chunk. [Index encoding](index.vive) · [Physical byte offsets and stock seeks](check_index.py) · [Index observations](index-results.json)

The same checked procedure computes seek offsets and final Segment and Cluster sizes. Its Lean certificate reads the actual procedure, runs its instruction sequence in the Core reference machine and proves that the public result stays vacant on refusal. On success, adding the offset to the payload start recovers the exact target, even at the largest word value. The native boundary tests exercise that success/refusal split with an untouched output sentinel. [Vive procedure](position.vive) · [Lean proof](Position.lean)

Track encoder names are preserved in both output modes. Seekable output reserves one per-track Duration tag and fills it from that track's last packet end. A pipe publishes the available encoder tags with no speculative track duration. The global encoder tag defaults to `Vive`. The checked formatter uses integer milliseconds throughout, supports hours beyond 99 and writes nine fractional decimal places. [Tag encoding](tags.vive) · [Paired stock comparison](check_metadata.py)

The checked muxer parses global and track duration hints directly from borrowed metadata strings. It implements the clock, signed seconds, fractional, millisecond and microsecond forms used by the pinned FFmpeg parser. Invalid or nonpositive values supply a zero hint. The global hint takes precedence, otherwise the writer chooses the larger selected track hint. The C adapter obtains dictionary strings and passes their byte views. On Linux, 6,477 values and 576 tag combinations matched the pinned FFmpeg parser under both GCC and Clang. Six additional metadata inputs went through stock, the previous writer and both new CLI profiles over files and pipes. Every packet and Segment Info value matched. [Checked parser](duration.vive) · [Oracle replay](check_duration.py) · [Recorded observations](duration-results.json)

## Run

Start with the [Matroska reader example](../matroska/README.md#copy-an-audio-track).
Keep `WORK`, `STOCK` and the generated two-track `input` from that example.
The recode build links FFmpeg libraries for the codec stages and writes the
Matroska container with the checked muxer. Create a file and a pipe capture,
then check their packets and the seekable file's cue positions.

```sh
./dev build vive nativeC
CORE="$PWD/core"
python3 ports/ffmpeg/build.py --parallel-recode --ffmpeg-build "$STOCK" \
  --native-c "$CORE/.lake/build/bin/nativeC" --out "$WORK/recode"
"$WORK/recode/vive-ffmpeg" -v error -y -threads:v 1 -f matroska -i "$input" \
  -map 0:v:0 -map 0:a:0 -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 \
  -c:a copy -f matroska "$WORK/output.mkv"
python3 ports/ffmpeg/mkv_mux/check.py --native "$CORE/.lake/build/bin/nativeC" \
  --runtime "$CORE/runtime" --stock-build "$STOCK" --work "$WORK/wire"
python3 ports/ffmpeg/mkv_mux/check_custody.py --bin-dir "$CORE/.lake/build/bin"
python3 ports/ffmpeg/mkv_mux/check_scope.py --cc clang --ffmpeg-build "$STOCK" \
  --app-build "$WORK/recode" --out "$WORK/writer-test"
python3 ports/ffmpeg/matroska/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
  --runtime "$CORE/runtime" --out "$WORK/demux"
"$WORK/recode/vive-ffmpeg" -v error -y -threads:v 1 -f matroska -i "$input" \
  -map 0:v:0 -map 0:a:0 -c:v mpeg4 -bf 2 -g 12 -q:v 3 -threads:v 1 \
  -c:a copy -f matroska pipe:1 > "$WORK/stdout-capture.mkv"
python3 ports/ffmpeg/mkv_mux/check_readers.py --probe "$WORK/demux/mkv-probe" \
  --stock "$STOCK/ffmpeg" --file "$WORK/output.mkv" --pipe "$WORK/stdout-capture.mkv" --report "$WORK/readers.json"
python3 ports/ffmpeg/mkv_mux/check_index.py --ffprobe "$STOCK/ffprobe" \
  --report "$WORK/seeks.json" "$WORK/output.mkv"
```

Run `check_scope.py` with the compiler used for the stock build (Clang in the example). For timing and size of the full command, see the [matched muxer study](bench/README.md).

The Linux replay used Core `e293808d`, FFmpeg `239f2c73` and the demuxer from `e2cd381`. The public, diagnostic and ASan/UBSan binaries each passed eight input cases over file and stdout. The three retained workloads matched stock packet order, timestamps, payloads, 177 decoded pictures and 322,008 PCM samples. On the medium file the independent Vive reader and stock FFprobe both consumed all 132 packets in nine Clusters. The same packets occupied 99 Clusters on stdout. The native scope tests also exercise stale, fabricated, cross-thread and exhausted tickets and empty audio/video packet behavior. These are functional runs. [Recorded observations](results.json) · [Stock media and Duration comparison](../results/recode/av/00f9b02/linux/admit.py)
