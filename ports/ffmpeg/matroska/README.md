# Checked Matroska demux and elementary stream copy

Use the standalone reader to inspect a packet or copy a selected elementary
stream. For FFmpeg’s own Matroska and WebM callbacks, go to the
[registered reader](#registered-reader). To write a new container see the
[recode muxer](../mkv_mux/README.md).

## Copy an audio track

Use the [stock build and scratch directory](../libraries.md#choose-the-build)
(`STOCK` and `WORK`) from the repository root. The probe check creates a
two-track fixture in scratch. Extract its first audio track with both commands.

```sh
python3 ports/ffmpeg/matroska/build.py --out "$WORK/native"
python3 ports/ffmpeg/matroska/check.py --app "$WORK/native/mkv-probe" \
    --stock-build "$STOCK" --work "$WORK/fixtures" --report "$WORK/probe.json"
python3 ports/ffmpeg/build.py --out "$WORK/app"
app="$WORK/app/vive-ffmpeg"
input="$WORK/fixtures/video_first_eof-input.mkv"
"$app" -f matroska -i "$input" -map 0:a:0 -c:a copy -f s16le "$WORK/audio.s16le"
"$STOCK/ffmpeg" -v error -i "$input" -map 0:a:0 -c:a copy -f s16le "$WORK/ref.s16le"
cmp "$WORK/audio.s16le" "$WORK/ref.s16le"
```

`cmp` exits 0 on byte equality. Run `"$WORK/native/mkv-probe" --all "$input"`
to inspect the packet records for both tracks. The standalone command selects
a track by its order among streams of the requested kind.

## Choose the elementary format

The standalone reader and the registered callback share the variable-length size decoder. [Block lacing](lace.vive) · [Registered packet comparison](lacing/check.py) The streaming element reader shares the standalone scanner’s width-marker rule. Surface decodes lengths and scalar values, fills strings and binary data, and opens nested levels. FFmpeg supplies AVIO and native allocations. [Number reader](number/input.vive) · [Element readers](number/elements.vive) · [Document checks](number/check.py) · [Metadata and attachment comparisons](number/element_cases.py)

The standalone `vive-ffmpeg` reads one Matroska Segment, selects a video or audio stream and writes its stored access units. It handles MPEG-4 Part 2 ASP, AVC/H.264, FFV1, signed little-endian PCM16, FLAC, AAC-LC and mono/stereo Opus. For decoded-media scope, consult the separate [FFV1](../ffv1/README.md), [FLAC](../flac_decode.md), [Opus](../opus/README.md), and [AVC NAL](../h264_nal.md) guides; packet extraction alone does not qualify decoding. The checked Vive code parses EBML, creates borrowed packet spans, splits laced blocks and supplies their presentation times. The host reads the file or pipe and writes each selected span. With pipe input and stdout, the command emits a complete packet as soon as its block arrives. Named destinations are staged through validated EOF. Regular input files use the mapped reader and stage either destination through validation. A physical write error can leave a prefix. [CLI adapter](command.c) · [Checked header and track parsing](header.vive) · [Packet iteration](packet.vive)

```sh
"$app" -f matroska -i input.mkv -map 0:a:0 -c:a copy -f s16le audio.s16le
"$app" -f matroska -i pipe:0 -map 0:v:0 -c:v copy -f m4v pipe:1
"$app" -f matroska -i input.mkv -map 0:v:0 -c:v copy -bsf:v dump_extra -f m4v video.m4v
"$app" -f matroska -i avc-flac.mkv -map 0:v:0 -c:v copy -f data video.packets
"$app" -f matroska -i opus.mkv -map 0:a:0 -c:a copy -f data audio.packets
```

Plain M4V emits the selected packet bytes. Some Matroska inputs keep the MPEG-4 configuration only in CodecPrivate. On the four-picture fixture, stock’s plain 497-byte stream fails elementary decoding without that information. Stock’s explicit `dump_extra` adds the 50-byte configuration to the key packet, and the resulting 547-byte stream decodes to the same 36,864 YUV bytes as the original container. `dump_extra=freq=all` produces 697 bytes on this input. Vive matches those byte streams, including suppression of a prefix already present. The checked filter reads the VOP coding type for initial key-picture admission and for the default keyframe-only mode. [Checked filter](m4v.vive) · [Pinned FFmpeg filter](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/dump_extradata.c)

The data mux writes stored packet payloads in order. For AVC they are length-prefixed NAL units, for FLAC they are frames without a file header, for AAC they are access units without ADTS headers, and for Opus they contain only the coded packets. These bytes match pinned FFmpeg’s `-f data`. Initialize a decoder with the span returned for that track, or use an appropriate elementary muxer. The `s16le` and `m4v` commands require PCM16 and MPEG-4 Part 2 respectively. AVC data copy starts on an IDR picture. A marked non-IDR recovery point before the first IDR is refused in this profile. [Codec metadata and data-copy admission](codecs.vive)

## Registered reader

The registered demuxer works with FFmpeg's AVIO, stream metadata, packets and
native allocations. Identify the stage where the observed behavior changes,
then use its focused comparison with the [configured pair](../libraries.md#choose-the-build).

| What to inspect | Registered providers |
| --- | --- |
| Format recognition, parser position or end of segment | [Stream probe and recovery](stream/README.md), [header](header/README.md), [EBML numbers](number/check.py), [element parser](parser/README.md) and [schema traversal](schema/README.md) |
| Missing stream, metadata or decoder configuration | [Tracks](tracks/README.md), [track metadata](track_metadata/README.md), [tags](tags/README.md) and [FLAC private data](flac_private/README.md) |
| Packet boundaries, timestamps or payload | [Block reader](block_reader/README.md), [lacing and delivery](blocks/README.md), [compression](compression/README.md), [codec frames](codec_frames/README.md) and [frame publication](frame_output/README.md) |
| Side data lost in a remux | [Block additions on input](additional/README.md) and [BlockAdditions on output](additions_mux/README.md) |
| Wrong first packet after input `-ss` or `ffprobe -read_intervals` | [SeekHead and deferred cues](seekhead/README.md) and [per-track cue lookup](seek/README.md) |

## Reader boundary

The mapped native exports borrow one immutable source span and publish their results only on success. Their offsets start at byte zero of that span. `vive_mkv_visit` delivers the first video and audio tracks. `vive_mkv_visit_all` delivers every supported track in physical packet order, including additional audio streams. Both use the same checked parser. [Native signatures and callback layout](matroska.h) · [Visitor](reader.c)

1. `vive_mkv_open` returns the segment end, track bounds, first cluster offset, timestamp scale in nanoseconds and optional Segment Duration. A missing duration has width zero. A present value retains its positive finite IEEE-754 bits in Segment ticks.
2. `vive_mkv_select` returns the first video and audio track numbers in physical track order. Zero denotes an absent kind. `vive_mkv_track` enumerates dimensions or PCM sample rate/channels, CodecPrivate, default duration in nanoseconds and the lacing permission. The appended fields give the codec ID, the stored Track BitDepth when present and the decoder initialization offset/length. For AVC this is an avcC record with complete SPS and PPS. For FLAC it is the 34-byte STREAMINFO payload inside CodecPrivate.
3. `vive_mkv_packet` scans physical blocks from the saved cursor, cluster bound and timestamp. It returns the file position, data range, physical key flag, first PTS, optional explicit BlockDuration and lacing mode. A track of zero marks EOF.
4. `vive_mkv_laces` validates the whole block before writing any records to caller-owned scratch. Each of at most 256 records uses 32 little-endian bytes for the frame offset, size, PTS and duration. Xiph sizes, fixed partitions, unsigned first sizes and biased signed EBML deltas all run in Vive. The final size consumes the remaining data. Explicit BlockDuration takes priority, followed by track default duration. For each lace, the checked libavutil rescaler rounds the cumulative duration toward zero. Subtracting consecutive results distributes fractional ticks without overflowing the product. The source adaptation retains its LGPL-2.1-or-later license. [Checked timestamp arithmetic and attribution](../avutil/time/README.md) UINT64_MAX denotes missing BlockDuration; INT64_MIN denotes a missing PTS. [Checked lacing](lace.vive) · [Pinned demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/matroskadec.c)

The profile admits Info and Tracks before the first Cluster, finite or unknown-size Segments and Clusters, SimpleBlock and BlockGroup, up to 64 supported tracks, mono/stereo PCM16 and FLAC with up to eight channels at an integral rate. Select either track from a single-track file. The primitive reader handles 1–8-byte VINTs and canonical 1–4-byte element IDs, including Matroska ID 0x80. The probe skips finite Cues, Tags and other metadata outside its report. The sequential reader does not seek. CRC verification, other codec families, track transforms and BlockAdditional data remain open. The M4V key scanner covers a single VOP per access unit. The linked video decoder and its reordered DTS are outside the demux implementation. [EBML reader](ebml.vive) · [EBML specification](https://www.rfc-editor.org/rfc/rfc8794.html) · [Matroska specification](https://www.rfc-editor.org/rfc/rfc9559.html)

## FFV1 and AAC

For native `V_FFV1`, the reader passes the configuration record unchanged. It checks the IEEE CRC-32 of nonempty records, and accepts the empty private data used by inline versions 0/1. The FFV1 decoder validates the entropy-coded configuration and picture data. The first range-coded bit determines keyframe admission for data copy, even if the SimpleBlock flag disagrees. This covers the stock native Matroska mapping. Video-for-Windows packets have a different CodecID and initialization layout. [Checked configuration](aac_ffv1.vive) · [Codec mapping](https://www.matroska.org/technical/codec_specs.html#v_ffv1) · [FFV1 format](https://www.rfc-editor.org/rfc/rfc9043.html#section-4.3)

For `A_AAC`, the supported configuration has audio object type 2 (LC), an indexed sampling frequency, a standard channel configuration and 1,024 samples per frame. The reader checks the two-byte form and FFmpeg’s five-byte implicit SBR-off form against Track sampling rate and channel count. A decoder receives the original AudioSpecificConfig. For a track with CodecDelay, checked integer rescaling produces the delay in Segment ticks and samples using nearest rounding. Visitors receive those as track columns 13–15 (`ns, ticks, samples`) and frame column 4 carries the initial sample skip once, including on laced blocks. Packet timestamps include the delay and may be negative. A missing timestamp remains the signed minimum word. The mapped and streaming visitors share that logic. [Track configuration and clock](aac_ffv1.vive) · [Laced timestamps](lace.vive) · [Matroska codec delay](https://www.rfc-editor.org/rfc/rfc9559.html)

The AAC reader refuses a nonzero TrackOffset (`0x537f`), program-config-element channel layouts and active SBR/PS. SeekPreRoll is a different element (`0x56bb`). The earlier reader skipped it. The current audio track visitor reports its nanoseconds and sample count in columns 16 and 17. The initial FFV1/AAC report records the earlier reader’s eight configuration refusals. The current probe separately checks that FFV1’s original CodecPrivate position and normalized initialization position agree. [End-to-end decoder fixtures](ffv1_aac_check.py) · [Initial FFV1/AAC results](ffv1-aac-results.json)

BlockGroup DiscardPadding is a signed big-endian duration in nanoseconds. The detailed block visitor retains the original word in column 11. Frame columns 4–6 give leading samples, trailing samples and whether skip side data exists. A nonzero stored duration can round to zero samples. On our matched 44.1 kHz AAC file, +1 ms trims 44 trailing samples and −1 ms trims 44 leading samples. FFmpeg applies a group’s value to each lace. On the first packet of a track with codec priming, the initial skip replaces both group trims. For a video-only track, zero sample rate produces present side data with zero audio samples. Unrepresentable 32-bit sample counts refuse before any frame of that block is published. The data mux emits original compressed bytes. The test-only decoder consumes both trim values. The pipe harness feeds stdin independently while it drains stdout and stderr. This lets both ends make progress when their kernel buffers fill. [Pipe test helper](../pipe_test.py) · [Checked trim arithmetic](lace.vive) · [Pinned demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/matroskadec.c#L4067) · [Initial-skip precedence](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/demux.c#L1548) · [Real decoder comparisons](padding_check.py) · [Padding results](padding-results.json)

## Opus in Matroska

`A_OPUS` accepts a 19-byte version-1 `OpusHead` for channel mapping family zero. It checks mono/stereo channel count and the original input rate against the TrackEntry. `CodecDelay` must express header pre-skip at 48 kHz, rounded to the nearest nanosecond. Native encoder output normally sets `SeekPreRoll` to 80 ms. This is metadata for a future seek operation. Sequential decoding applies only the initial skip and each block’s signed DiscardPadding. [Shared OpusHead and packet parser](../opus/packet.vive) · [Matroska Opus mapping](https://www.matroska.org/technical/codec_specs.html#a_opus) · [Opus identification header](https://www.rfc-editor.org/rfc/rfc7845.html#section-5.1)

Frame column 7 gives a packet’s coded samples at 48 kHz. Column 3 continues to give its stored duration in Segment ticks when available. Every Opus packet in a laced block is checked before any lace in that block is published. Matroska stores block timestamps. Ogg stores a page granule for the last completed packet. The cross-container check compares both independent stock encodings, the decoded PCM and the Ogg end granule against Matroska’s coded samples less the leading and trailing trims. [Measured Opus cases](opus-results.json) · [Container check](opus_check.py) · [Registered packet parser check](../opus/check.py) · [Opus packet framing](https://www.rfc-editor.org/rfc/rfc6716.html#section-3)

## Reading a pipe

The streaming visitor retains complete pre-cluster metadata and one SimpleBlock or BlockGroup. Its header callback lends immutable bytes until the visit ends. Its frame callback lends the packet bytes only until that callback returns. Positions in both callbacks are absolute input offsets. A streamed Segment of unknown size reports `UINT64_MAX` for its end. The mapped visitor can report the measured end of that Segment. [Borrowed callbacks](matroska.h) · [Checked element scheduling](stream.vive) · [Host I/O](stream_reader.c)

The CLI reads enough bytes for each checked EBML header, then retains, drains or visits the body as directed by Vive. A Cluster may be longer than the retained buffer. Pre-cluster metadata is limited to 16 MiB and a single retained block to 64 MiB. Finite optional metadata after a Cluster drains through a 32 KiB buffer. A late corrupt element returns failure. Stdout may already contain complete earlier packets. A named destination keeps its previous contents. One-byte producer writes, finite and unknown boundaries and real held-open MPEG-4, PCM, AVC and FLAC inputs are covered by the pipe fixture. [Pipe fixture](stream_check.py) · [Published observations](stream-results.json)

An unknown-sized Cluster can end at its finite parent. For the small manufactured `segment-0-cluster-1` file, FFmpeg 8.1.1 logs an unknown-sized-child diagnostic and recovers both packets. The Vive reader accepts the finite parent boundary directly. [EBML unknown data sizes](https://www.rfc-editor.org/rfc/rfc8794.html#section-6.2)

## Qualification

Reuse `WORK` and `STOCK` from [Copy an audio track](#copy-an-audio-track).
For the decoder comparisons, set `CC` to the compiler that built FFmpeg
because the clients reuse its link flags.

```sh
export CC=clang
python3 ports/ffmpeg/matroska/command_check.py --app "$WORK/app/vive-ffmpeg" \
  --stock-build "$STOCK" --work "$WORK/cli" --report "$WORK/copy.json" \
  "$WORK/fixtures/video_first_eof-input.mkv" "$WORK/fixtures/offset_audio-input.mkv" "$WORK/fixtures/laced_mpeg4.mkv"
python3 ports/ffmpeg/matroska/stream_check.py --probe "$WORK/native/mkv-probe" \
  --client "$WORK/app/vive-ffmpeg" --stock-build "$STOCK" \
  --work "$WORK/windowed" --report "$WORK/windowed.json" \
  --refusal-fixtures "$WORK/fixtures" --refusal-report "$WORK/probe.json" \
  "$WORK/fixtures/video_first_eof-input.mkv"
python3 ports/ffmpeg/matroska/ffv1_aac_check.py --probe "$WORK/native/mkv-probe" \
  --client "$WORK/app/vive-ffmpeg" --stock-build "$STOCK" \
  --work "$WORK/ffv1-aac" --report "$WORK/ffv1-aac.json" \
  --media "$WORK/fixtures/video_first_eof-input.mkv"
python3 ports/ffmpeg/matroska/opus_check.py --probe "$WORK/native/mkv-probe" \
  --client "$WORK/app/vive-ffmpeg" --stock-build "$STOCK" \
  --work "$WORK/opus" --report "$WORK/opus.json"
python3 ports/ffmpeg/matroska/padding_check.py --probe "$WORK/native/mkv-probe" \
  --client "$WORK/app/vive-ffmpeg" --stock-build "$STOCK" \
  --work "$WORK/padding" --report "$WORK/padding.json" \
  --media "$WORK/fixtures/video_first_eof-input.mkv"
```

Add `--sanitize` to either build command for ASan and UBSan. The ordinary probe links only libc on macOS; FFmpeg is an independent test program. The corpus checks selected payloads byte-for-byte, block positions, codec-private bytes, stored PTS, ticks and physical key flags. The raw decoder consumes only the extracted M4V access units and configuration. Display-order YUV and PCM bytes are compared with stock whole-file decoding. A crafted referenced group holds an intra picture. Stock’s demuxer reports it non-key, while its MPEG-4 parser recognizes the picture as key. The packet probe reports the container flag. [Probe checker](check.py) · [Real command checker](command_check.py)

On the three-track file, the first-track visitor returned 9 packets. The all-track visitor returned 24 packets with all 161,401 payload bytes matching stock, including the 15 packets from the third track. Pass `--all` to the standalone probe to enumerate them. [All-track results](all-tracks-results.json)

The first no-lacing milestone at `e2cd3813` passed 87 packets and 26 refusals on eight fixtures, including unknown Segment/Cluster boundaries. The later lacing and CLI results are recorded separately. [First milestone](results.json) · [Lacing cases](lacing-results.json) · [Stream-copy cases](copy-results.json)


The AVC/FLAC checker generates stock Matroska with retained Baseline, High and High 10 AVC, mono 16-bit FLAC and stereo 24-bit FLAC. It passes only the checked decoder initialization bytes and individual packet spans to stock libavcodec. That test consumer never opens a Matroska demuxer. It compares every returned audio sample and display pixel with the full stock command. [Standalone codec checker](codec_check.py) · [Test-only decoder](codec_oracle.c) · [Codec results](codec-results.json)
