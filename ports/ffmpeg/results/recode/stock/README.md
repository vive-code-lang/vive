# Stock MPEG-4 decode and re-encode

FFmpeg 8.1.1 recodes a single zero-origin CFR video stream from Matroska into Matroska. The fixture uses 96×64 progressive, limited-range YUV420P, 24000/1001 pictures per second and 4:3 sample aspect ratio. Both native MPEG-4 encodes use `-bf 2 -g 12 -q:v 3 -threads:v 1`. The input decoder also uses one thread. This record qualifies the stock behavior for a future checked scheduler.

A second process decodes the compressed input to headerless YUV in display order. Another stock invocation reopens those bytes with the measured cadence, aspect ratio, range and chroma location. Every positive-length case compares the ordered compressed payloads byte for byte, stream parameters and extradata, normal and `+nofillin` packet timelines, picture types, and every decoded Y/U/V byte. The 29-frame recode changes 16 of the source packets and changes decoded pixels. All 12 direct/raw pairs passed, with 90 encoded pictures in each arm.

| Input length | Last picture emitted on decoder drain (ms) | Encoder packet PTS emitted on drain (1001/24000 s) |
|---:|---:|---|
| 1 | 0 | 0 |
| 2 | 42 | 0, 1 |
| 3 | 83 | 2, 1 |
| 4 | 125 | 1, 2 |
| 29 | 1168 | 26, 28 |

For the 29-frame file, the encoder accepted three pictures before returning its first packet. Its first four PTS were 0, 3, 1, 2 with DTS −1, 0, 1, 2. The first packet reached the muxer at PTS 0, DTS −42, duration 42 ms. Reopening the result normally returned DTS −41 and duration 41 ms. With timestamp fill disabled the first DTS was absent. The one-frame file reached the muxer with PTS and DTS both 0. The tables preserve the flags and clocks for every packet.

Caps of 1, 2, 3, 4 and 12 select that many input pictures and still flush the encoder. For example, capping at 3 made the encoder return PTS 0, 2, 1, compared with 0, 3, 1 at the start of the full run. A cap of 32 drained the 29-frame input normally. At a cap of 0, both commands exited successfully with no encoder input or packets. Both wrote 610-byte Matroska files that stock ffprobe could not open. The number of pictures the stock decoder reads ahead before a cap can vary with thread scheduling.

## Cross-host comparison

Stock on macOS ARM64 and Linux x86-64 passed the same 12 direct/raw pairs locally. All 129 source and output packet entries match across hosts on clocks, flags and encoder phase. A second Mac run also reproduced its packet and picture tables exactly. With the 2-picture cap, it decoded 4 pictures before stopping where the first run decoded 6. Both encoded exactly 2 pictures.

The default native encoders produced four different packets when encoding the same 29-frame Y4M input on the two hosts. Decoding those two files yielded 1,234 differing U samples, each by one or two code values. All Y and V samples matched. With CPU features forced off, all 29 compressed packets matched. Giving both decoders each identical compressed input yielded identical 267,264-byte YUV outputs across hosts under native and scalar dispatch, with both automatic and simple IDCT. The acceptance runs use the native encoder on each host. [Linux receipt](linux/summary.json) · [Fixed-input controls](cross-host.json)

## Reproduce

Use an unmodified FFmpeg and ffprobe from the [pinned builtin build](../../../upstream/media.md). From the repository root, run

```sh
python3 ports/ffmpeg/recode/stock_check.py \
  --stock-build .research-cache/ffmpeg/vive-media-reverse-builtin/stock \
  --report .research-cache/ffmpeg/recode-report
```

Add `--work DIR` to keep the generated source clips, packed YUV, Matroska outputs and actual `-debug_ts` logs. The runner locates a drain using the EOF notification in each worker’s own log. It does not rely on message ordering between separate worker threads.

- [summary.json](summary.json) records the version, video profile, caps and drain counts.
- [streams.tsv](streams.tsv) records each input and output stream’s geometry, color metadata, clocks and codec extradata.
- [decoder.tsv](decoder.tsv) gives each picture reported by the real stock input decoder, including any read-ahead.
- [pictures.tsv](pictures.tsv) gives decoded display times, picture types and YUV CRC32 for the input and output files, plus the submitted encoder time for output pictures.
- [packets.tsv](packets.tsv) joins encoder output, pre-mux submission and the two demux views. The raw fields come from ffprobe with `+nofillin`. Empty cells mean an unreported value or unavailable stage. The CRC32s identify the captured media. The comparisons use the complete byte strings.
