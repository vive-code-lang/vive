# ProRes

The classic ProRes parser and decoder share the codec-tag mapping in [profile.vive](profile.vive). The parser inspects an existing packet. The decoder reads its frame header, publishes the color and geometry fields, allocates a frame through FFmpeg, and schedules one or two pictures. [Classic parser](parser/frame.vive) · [Frame driver](decoder/decoder.vive) · [Frame header](decoder/frame.vive)

Each picture describes slices in macroblock order. The remaining width at the end of a row determines which powers of two fit. The decoder keeps the slice table when its size matches the previous picture. Within each slice, Surface reads the plane lengths, scales quantization matrices, decodes DC and AC coefficients, and places transformed blocks using each output plane's signed byte stride. Alpha has its own bitstream. [Picture directory](decoder/picture.vive) · [Planes](decoder/planes.vive) · [Coefficient decoding](entropy/) · [Inverse transforms](dsp/) · [Alpha](alpha/)

FFmpeg owns packets, frames, slice scheduling, buffer lifetimes and hardware callbacks. The adapters borrow those objects for the duration of a call. A hardware-backed frame follows the registered accelerator's start, slice and end callbacks. [Frame adapter](decoder/prores_decoder_frame.h) · [Slice adapter](decoder/prores_decoder_slice.h)

The alpha decoder bounds each read by the declared alpha plane length. Pinned FFmpeg 8.1.1 can read from the following slice when that length is too short. For an alpha-bearing slice with an empty alpha payload, the Surface decoder reports invalid data. Tests compare these cases with a native control that enforces the slice boundary. [Retained control](../../../benchmarks/studies/ffmpeg/reservation_products/video/prores-family/consumer-repaired.patch)

The classic encoders share the profile tags, forward integer DCT and coefficient codebooks. The Anatoliy encoder chooses slice quantizers by retrying at a different scale. The Kostya encoder can also estimate slice cost and select quantizers against a frame budget. Both emit checked Surface packets through their original AVCodec names. [Anatoliy encoder (`prores` and `prores_aw`)](aw_encoder/README.md) · [Kostya encoder (`prores_ks`)](ks_encoder/README.md)

ProRes RAW has its own parser, tile entropy and Bayer reconstruction. At the right edge, it splits residual tile widths into decreasing powers of two. The decoder guide explains how this agrees with the corrected upstream implementation and Apple's independent decoder. [RAW parser](raw_parser/) · [RAW decoder](raw_decoder/README.md)

## Compare a build with stock

Build both tools with the [combined FFmpeg builder](../upstream/media_build.py). The check compares decoder return codes and state, retained frames and complete output pixels.

```sh
python3 ports/ffmpeg/prores/decoder/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/prores-check
```

The retained inputs cover Proxy, HQ and 4444. The recovery sequence interleaves valid frames with allocator refusal, unsupported versions, malformed headers, skipped frames and skipped alpha. The probe runs each sequence through the public send/receive API and the registered decode callback. It compares ordinary output, reversed rows, independently padded planes, and both layout changes together with the visible pixels from stock's ordinary layout. [Frame allocator](decoder/check_frame.c) · [Packet histories](../../../benchmarks/studies/ffmpeg/reservation_products/video/prores-family/fixtures) · [AVCodec probe](../../../benchmarks/studies/ffmpeg/reservation_products/video/prores-family/registered.c)
