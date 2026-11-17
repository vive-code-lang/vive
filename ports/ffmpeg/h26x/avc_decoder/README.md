# H.264 decoder entry and frame output

`--enable-libvive-avc-decoder` runs the callbacks registered by FFmpeg's H.264 decoder through Surface. The original codec descriptor, options and public ABI remain available to libavcodec clients.

| Source | Responsibility |
| --- | --- |
| [Lifecycle](lifecycle.vive) | Allocate and release pictures, slice contexts, table maps and pools. Unwind partially initialized decoders. |
| [Packet](packet.vive) and [NAL scheduling](nals.vive) | Admit packets and avcC records, interpret NAL order, select software or hardware decode services, and schedule slices and frame-thread setup. |
| [Flush](flush.vive) | Reset picture order at IDR, compact the delayed queue after a seek, and release each retained picture on flush. |
| [Output](output.vive) | Select delayed pictures within a key-frame/MMCO interval, duplicate missing fields, emit film grain and video encoding parameters, and transfer AVFrame references. |
| [Decoder callbacks](aux.vive) | Fill error-concealment caches, deliver horizontal bands, report reorder depth and format green-metadata diagnostics. |

The adapter projects FFmpeg structures and calls the existing frame, allocation, thread and hardware APIs. Slice reconstruction, parameter-set decoding and the decoded-picture buffer have their own providers.

Build from the repository root with the pinned FFmpeg 8.1.1 archive and upstream FATE samples.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-h264-decoder
for mode in stock vive; do
  python3 -m h26x.avc_decoder.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-h264
done
python3 -m h26x.avc_decoder.check "$w" \
  "$FATE_SAMPLES/h264-conformance/CABREF3_Sand_D.264" \
  "$FATE_SAMPLES/h264-conformance/FRext/FRExt_MMCO4_Sony_B.264"
```

The direct checks compare allocations and refusal cleanup, NAL scheduling, concealment writes, drawing callbacks, output metadata and field bytes against the pinned implementation. The public client flushes midstream, replays the input, flushes after EOF and plays it again with one and three decode threads. Both modes compare pixels, timestamps, flags, error indicators and frame-level encoding metadata. The single-thread run also compares every macroblock QP. Stock returned different per-block QPs across identical three-thread runs on the interlaced `CABREF3_Sand_D.264` and the progressive `h264refframeregression.mp4`.
