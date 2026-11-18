# VP8 software decoding

Vive provides the packet decoder for raw VP8 video. The original FFmpeg `vp8` decoder can call its header reader, macroblock readers, picture scheduler and pixel routines in place. A second registration, `vp8_vive`, drives the checked picture raster directly with `AVPacket` and `AVFrame`. It uses the same codec ID, pixel format and public send/receive API. Lookup by codec ID continues to select `vp8`.

The video session keeps the last, golden and alternate references across packets, including hidden updates. A keyframe can replace all three and change dimensions. A discarded frame still advances its packet header state. The registered reader admits FFmpeg's padded entropy partitions and preserves the caller's untouched pixels when a damaged row ends early. A standalone packet caller supplies the exact byte span. [Session and probabilities](../session.vive) · [Reference slots](../reference.vive) · [Inter raster](../inter_raster.vive) · [AVFrame adapter](vp8_frame.h)

The original registration keeps FFmpeg's frame and slice scheduling and hardware negotiation. The named raster is a single software decoder and uses FFmpeg's picture allocator, format negotiation and output references. Libvpx encoding and platform hardware decoders remain separate registrations. [Original frame header](../native_header/frame.vive) · [Original macroblock decoding](../native_tokens/README.md)

The combined FFmpeg build consumes the decoder through its package definitions. To run the registered comparison, supply pristine and checked FFmpeg build directories and the upstream WebM test vectors. The checks use the published frame digests and the dimensions encoded in each packet, including resolution changes and hidden pictures.

```sh
python3 ports/ffmpeg/vp8/decoder/check.py \
  --stock "$STOCK" --checked "$CHECKED" --vectors "$VECTORS" --report "$WORK/vp8.json"
```

A second check supplies its own AVFrame allocator, rejects a format or an allocation, inverts picture pitch, and holds a frame through drain, flush and close. It also exercises truncated key and inter residuals before decoding later pictures.

```sh
python3 ports/ffmpeg/vp8/decoder/check_recovery.py \
  --stock "$STOCK" --checked "$CHECKED" --vectors "$VECTORS"
```

The [WebM conformance vectors](https://chromium.googlesource.com/webm/vp8-test-vectors/+/8afcf0579a9d5221ff892dd197af21ac3d56962d) are test inputs and stay outside the source tree. The upstream [WebP decoder](../../webp/registered/README.md) uses the same intra-picture transforms and keeps its own keyframe initialization and public behavior.
