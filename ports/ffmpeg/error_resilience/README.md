# Shared video error concealment

FFmpeg's H.264, MPEG-1/2/4, H.263, MSMPEG4/WMV, VC-1 and RealVideo decoders share an error map. With `--enable-libvive-error-resilience`, Surface owns its four public operations: allocating the map, starting a picture, recording each slice, and reconstructing a damaged picture. Each decoder still supplies its own macroblock reconstruction callback. [Pinned FFmpeg implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/error_resilience.c)

- [state.vive](state.vive) records the independently damaged motion, AC and DC partitions. It handles disjoint slice updates, propagates damage in both scan directions, and updates macroblock types and skip maps.
- [frame.vive](frame.vive) decides whether a picture can use the available references, selects intra, predicted or bidirectional recovery, reconstructs macroblocks, and releases temporary motion storage. It preserves the decoder's existing rejection of field pictures and hardware-accelerated frames.
- [motion.vive](motion.vive) tests candidate vectors against already reconstructed neighbors, waits for reference rows as needed, and chooses whether intra reconstruction has enough spatial support.
- [pixels.vive](pixels.vive) restores missing DC values, smooths and repaints blocks, and filters block edges in both directions.

The C adapter projects the existing ERContext, AVFrame and motion arrays into Surface span arguments. FFmpeg supplies allocation, atomic counters, thread progress, logging, its selected SAD comparison function, and the codec's decode callback. The adapter passes decoded planes and motion arrays in place.

## Run against FFmpeg 8.1.1

Set `FFMPEG_ARCHIVE` to the pinned source archive. The dedicated configuration enables all eleven decoder variants exercised below, the matching demuxers and the extradata filter needed by raw VC-1.

```sh
out=/tmp/vive-error-resilience
for mode in stock vive; do
  python3 ports/ffmpeg/error_resilience/build.py "$mode" --out "$out" \
    --archive "$FFMPEG_ARCHIVE" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
python3 ports/ffmpeg/error_resilience/check.py "$out/stock" "$out/link/libvive_error_resilience.a"
python3 ports/ffmpeg/error_resilience/streams.py "$out/stock/ffmpeg" "$out/vive/ffmpeg" "$FATE_SAMPLES"
make -C "$out/vive" SAMPLES="$FATE_SAMPLES" fate-h264
```

On Apple M5 the public differential matched stock across 220 contexts, including allocation failures, concurrently reported slices, damaged pictures, negative strides and absent references. It compared the resulting tables, planes, allocator state, 7,543 decode callbacks and 485 progress waits. The motion probe matched 1,200 searches and 71,712 reconstructed blocks. The pixel probe matched each of five operations on 1,536 pictures. [Direct checks](check.py)

Registered stock and Surface commands matched all 76 clean or damaged file/pipe comparisons, producing 2,444 frames. All eleven codec variants entered motion recovery on damaged input. Both builds matched the official goldens for 17 cross-codec FATE cases (1,027 frames per build) and 168 AVC conformance cases (16,979 frames per build). The [stream check](streams.py) replays 22 file/pipe comparisons from public FATE samples, including VC-1 streams truncated within their coded pictures. These are correctness measurements.
