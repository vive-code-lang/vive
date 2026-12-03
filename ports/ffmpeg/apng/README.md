# Standalone APNG

Use the standalone image command for APNG file or pipe input, frame timing, repeat control and compressed packet copy. [CLI examples and checks](CLI.md)

`apng_decode` publishes one play as contiguous full-canvas RGBA8 frames, with optional frame rectangles, encoded delays, disposal and blend operations, and presentation times. It verifies the complete datastream before publishing pixels, timing entries or the byte count. `vive_apng_info` checks container structure and returns canvas size, frame count and the stored `acTL.num_plays`. Zero means repeat indefinitely. A caller can replay the completed frames according to that count. [Public C API](apng.h) · [PNG animation structure](https://www.w3.org/TR/png-3/#apng-frame-based-animation)

`apng_encode` takes straight-alpha RGBA8 rectangles, explicit delay fractions, disposal and blend operations, and an optional full-canvas poster. Without a poster, the first frame occupies `IDAT`. With a poster, every animation frame occupies `fdAT`. The writer validates the dimensions, timing fields, operations and raw planes before emitting the signature. A stream or allocation error during encoding can leave a prefix. The caller selects the six static PNG predictor modes and ordinary or Adam7 scan order. [Encoder](encode.c)

## Container and raster

The checked parser validates chunk names, boundaries and CRCs, the global palette and transparency chunks, the frame count, contiguous `IDAT`, and the shared, gapless sequence of `fcTL` and `fdAT`. It computes each duration in the pinned demuxer's `1/100000` second time base. Denominator zero means 100. Numerator zero uses its default rate of 15 frames/s. Presentation time starts at zero and accumulates the rounded durations. [Parser](parse.vive) · [Pinned FFmpeg demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/apngdec.c)

Each animation frame gets a temporary ordinary PNG with its own dimensions and the global sample layout, palette and transparency. The checked static PNG decoder handles the scanline filters, Adam7, sample conversion and the registered FFmpeg transparency-key policy. A separate poster is decoded for validity and omitted from the animation. The compositor snapshots the displayed pixels before disposal. BACKGROUND clears only the frame rectangle and PREVIOUS leaves its saved canvas untouched. Fully transparent OVER source pixels preserve the previous pixel, including its color bytes. [Extraction](extract.vive) · [Compositor](compose.vive) · [Decode adapter](decode.c)

The encoder reuses the static PNG writer for each patch. Checked APNG code emits the header and control chunks, converts later `IDAT` payloads to sequenced `fdAT`, and computes CRCs through the existing PNG chunk writer. It buffers one compressed patch at a time. The C adapters own storage and streams. System zlib supplies DEFLATE and inflate through the static PNG adapters. [APNG chunk writer](encode.vive) · [Static PNG writer](../png_output.c)

## Compatibility

- The pinned decoder requires the first animation frame to fill the canvas, including when a separate poster precedes it. Both directions enforce this for stock-readable output. One-bit grayscale APNG and non-key, 16-bit alpha OVER are refused by both decoders. Other 16-bit layouts decode to RGBA8 through the static sample conversion. An opaque plane clears to opaque black because the pinned native plane has no alpha.
- FFmpeg 8.1.1 marks full-canvas BACKGROUND frames as key packets. For those frames and the first frame, it displays the source pixels directly even if the encoded operation says OVER. The exported metadata retains the encoded operation. [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pngdec.c)
- On packed grayscale at depths 2 and 4 and indexed color at depths 1, 2 and 4, nonzero horizontal patch offsets can produce different pixels in FFmpeg. Its row reader writes packed bytes at a byte offset before expanding the entire canvas row. In the eight-frame gray2 test, fresh processes using the identical binary and command produced multiple distinct raw outputs. This implementation places the decoded samples at the specified offsets. Five independently drawn two-frame cases cover that behavior. Zero-offset packed rectangles and 8-bit indexed transitions are included in the byte-equal stock corpus. [Run record](results-macos.json)
- The API returns RGBA8 and a one-play timeline. Native source-depth frame export, ancillary metadata transfer, APNG muxer delta optimization, byte-identical stock APNG encoding and streaming frame-by-frame decode remain outside this profile. Transactional decode stages a full play before publication. The historical upstream substitution checks replace only the scanline filter inside FFmpeg. The direct checks here exercise the standalone APNG parser, writer and compositor.

## Reproduce

For a local round-trip, use the [two-frame CLI example](CLI.md#round-trip-two-frames). The retained FATE run used the Core exporter at `fc5d5d5307b5efda65744ae73528238c06740a34`. For a fresh comparison, build `nativeC` from the checkout you are testing and follow the [pinned archive setup](../upstream/media.md) to obtain `.research-cache/ffmpeg/n8.1.1.tar.gz`. Run the commands below from the repository root. The preparation command downloads the five public APNG FATE inputs, builds stock and the registered scanline profile, and runs all seven applicable upstream targets. The test command builds the standalone driver and compares pixels and clocks with both binaries. [FATE assets](https://fate-suite.ffmpeg.org/apng/) · [Pinned FATE cases](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/apng.mak)

```sh
case_dir=$PWD/.research-cache/ffmpeg/apng-fate
native=$PWD/core/.lake/build/bin/nativeC
python3 ports/ffmpeg/apng/prepare_fate.py --out "$case_dir" --native-c "$native"
python3 ports/ffmpeg/apng/check.py --native-c "$native" \
  --stock "$case_dir/stock/ffmpeg" --registered "$case_dir/vive/ffmpeg" \
  --fate-builds "$case_dir" --fate-suite "$case_dir/fate-suite" \
  --results "$case_dir/apng-checks.json"
```

Repeat the check with `--sanitize` to instrument the standalone driver, C adapters and generated Core units with ASan/UBSan. System zlib and the stock comparison binaries retain their original instrumentation. The result includes generated source cases, encoder cases, malformed files with intact output sentinels, withheld timing and short capacities, finite/infinite play checks, external FATE animations and the generated `fate-lavf-apng` asset. [Producer](check.py) · [Retained result](results-macos.json)
