# Checked Matroska packet clocks

The command at `74636dab173f0f99b17c879a3445967cecf1b11b` matched stock FFmpeg on 15 packet-copy cases. Its diagnostic recorded the corrected PTS, DTS and duration immediately before each native mux write. Those values matched stock’s `-debug_ts` submissions within each mapped stream. The ordered Matroska packets, raw and reconstructed timestamps, payloads and decoded media also matched. Each run compared 336 output packets across the 15 cases, counting repeated file and pipe variants. [Ordinary observations](ordinary.json) · [Sanitized observations](sanitized.json)

| Clock case | Source and expected behavior | Archived diagnostic |
| --- | --- | --- |
| H.264 starts with two missing DTS values | The first two packets have PTS 0 and 125 ms. Stock assigns DTS −83 and −42 ms. | Submitted both stock DTS values. All 48 packets and 4,423,680 decoded YUV bytes matched. |
| H.264 elementary stream has neither timestamp | Stock submits absent PTS, DTS −80 ms, duration 42 ms and size 7,731. Matroska rejects the packet. | Submitted that tuple, reported the refusal and released the empty packet, output and input. |
| PCM timestamps step backwards | The first four input PCM packets have PTS/DTS 0, 64, 32 and 192 ms. Stock replaces the third pair with 64/64, leaving its 64 ms duration intact. | Submitted the same timecodes. All 16,384 original PCM bytes and all 14 independently generated RGB pictures survived. |
| Mid-GOP MPEG-4 with two leading B pictures | Stock writes 13 packets by default and all 15 with `-copyinkf`. Both decode to the same 11-picture suffix. | Matched both packet sequences, pre-mux clocks and decoded YUV bytes. |

The backwards PCM fixture starts as a stock Matroska file with CRC output disabled. The generator subtracts 96 ms from the third audio SimpleBlock’s signed relative timecode and reopens the result with stock `ffprobe`. Its other packet fields and payloads come from the original video and mono 16 kHz WAV. The stock and command files may have different SegmentUIDs, TrackUIDs or seek metadata. The JSON retains the packet timelines and comparison outcomes. The checker regenerates the media bytes. The earlier archive preserved missing DTS before muxing and uses its own checker and records. [Baseline replay](../baseline/README.md)

Both public and diagnostic executables rejected seven real failure cases. The diagnostic handled 19 additional injected failures and one retryable read. When the pipe reader closed after 8,192 bytes, both diagnostic runs observed ten successful writes, then EPIPE. The failed write consumed the reference and trailer cleanup also observed EPIPE. The exact number of preceding writes can depend on pipe scheduling. Refusals in the clock read and DTS setter retained the pending packet for an explicit drop. The public programs completed an unaffected copy when given the diagnostic failure and trace settings.

## Build and replay

The compiler, oracle, H.264 elementary stream and command came from the same `74636da` Git archive. Ordinary and instrumented programs linked the existing FFmpeg library suite from Vive `3859745a7f5d4e7df23629f502516a61c447a75a`. The oracle used its unmodified stock `ffmpeg` and `ffprobe` sibling. Both use FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The arm64 macOS runs used Apple Clang 21.0.0. [Library build record](../../combined/windows/builtin-macos-build.json) · [Binary sizes and sanitizer imports](arms.json)

Each sanitized executable imports nine ASan memory-access reporters and nine UBSan handlers. The ordinary executables import neither set. The checked program and command adapters were instrumented. The linked FFmpeg libraries use the release build. Halt-on-error sanitizer log directories remained empty and the two independently produced JSON files compare byte-for-byte.

Use the build commands in the [baseline replay instructions](../baseline/README.md#replay) with the clock revision and the same pinned suite. Run the clock archive’s checker once for each ordinary and instrumented pair. Its default command enforces all three corrected clock cases.

```sh
python3 "$archive/ports/ffmpeg/remux/check.py" --stock "$suite/stock" \
  --app "$archive/public/vive-ffmpeg" --diagnostic "$archive/diagnostic/vive-ffmpeg" \
  --report ordinary.json
python3 "$archive/ports/ffmpeg/remux/check.py" --stock "$suite/stock" \
  --app "$archive/public-sanitized/vive-ffmpeg" --diagnostic "$archive/diagnostic-sanitized/vive-ffmpeg" \
  --report sanitized.json
```
