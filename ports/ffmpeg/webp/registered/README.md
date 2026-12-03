# Registered WebP decoding

The FFmpeg 8.1.1 `webp` decoder reads VP8L images as ARGB and intra VP8 images as YUV420P. An ALPH chunk adds the fourth plane, including when a second VP8L stream compresses the alpha residuals. Checked Vive reads the RIFF chunks, both entropy formats, transforms, macroblocks, inverse filters and strided pixel output. The callback uses FFmpeg's frame allocator, EXIF reader and ICC side-data API. The source selection removes FFmpeg's original WebP and VP8 decode calls from the registered WebP object. [Chunk reader](packet.vive) · [Frame adapter](decode.inc) · [Integration patch](ffmpeg.patch)

The registered reader follows the upstream decoder's behavior for RIFF padding, repeated images, incomplete Huffman trees and exhausted VP8 range data. FFmpeg 8.1.1 skips ANIM, ANMF and XMP chunks. An animation-only packet returns its image-data error. The public standalone readers retain their own RIFF and entropy checks. [Standalone WebP](../README.md) · [VP8](../../vp8/README.md)

Build the provider with `python3 ports/ffmpeg/webp/registered/build.py --out "$LINK"`. Apply the integration patch to a clean FFmpeg 8.1.1 source tree, then configure it with `--enable-libvive-webp-decoder --extra-cflags="-I$LINK" --extra-ldflags="-L$LINK"`. The combined native build discovers the same provider through the package registry. [Package definition](../../upstream/packages/webp_decoder.py)

Run `make fate-webp fate-exif-image-webp` in the reference and checked FFmpeg builds with the upstream samples configured. The tests need IMAGE2, IMAGE_WEBP_PIPE, WEBP, RAWVIDEO, FRAMECRC and SCALE, along with ffmpeg and ffprobe. The following comparison uses those same builds, the original WebP and EXIF samples, and Pillow with WebP support. [Check the Python environment](../README.md#reproduce)

```sh
python3 ports/ffmpeg/webp/registered/check.py \
  --stock-build "$STOCK" --checked-build "$CHECKED" --link "$LINK" \
  --samples "$FATE_SAMPLES/webp" --out "$WORK/webp-compare"
```

The observer sends raw AVPackets through the registered codec and compares native frames, visible pixels, frame flags, metadata, decoder errors and drain behavior. Its corpus includes all three upstream animation inputs, the EXIF sample, forced VP8L transform and Huffman cases, independently encoded streams, metadata ordering, malformed entropy, frame threading and decoder discard options. It also provides initialized caller buffers for incomplete raw alpha and truncated multirow VP8 packets. [Corpus](check.py) · [Native observer](observe.c)
