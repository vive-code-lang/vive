# Apple Lossless decoding

FFmpeg's registered `alac` decoder uses Surface to read the QuickTime cookie, decode each channel element, recover Rice-coded residuals, apply adaptive prediction, restore low bits and produce planar samples. It accepts the pinned decoder's 16-, 20-, 24- and 32-bit formats and its one- through eight-channel layouts. The `extra_bits_bug` option selects the legacy order for stereo decorrelation.

The packet reader shares libavcodec's padded MSB cursor with other Vive audio codecs. The C adapter lends the actual packet and frame planes to checked procedures and uses FFmpeg's allocator, channel-layout, frame and logging APIs. A caller retaining a decoded frame keeps its AVBufferRefs across subsequent packets. [Frame lifecycle](frames.vive) · [Prediction](predict.vive) · [Rice decoder](rice.vive) · [Shared packet reader](../../bitstream/msb.vive)

The combined build enables `--enable-libvive-alac-decode`. In a configured build, run `make FATE_SAMPLES=/path/to/samples fate-alac fate-lossless-alac` to compare with FFmpeg's PCM references. Run the public and direct decoder tests against a configured stock checkout with the following command.

```sh
python3 ports/ffmpeg/alac/decoder/check.py "$STOCK_BUILD" "$FATE_SAMPLES/lossless-audio/inside.m4a"
```

`media.py` compares a stock and a Surface build on an iTunes recording, remuxed CAF/Matroska/M4A, seeking, file and pipe input, and fresh Apple-encoded CAF. It accepts an Apple packet decoder built from `apple.cpp` and the reference library, plus Apple's `alacconvert`. The qualified reference revision is `c38887c5c5e64a4b31108733bd79ca9b2496d987`. [Apple reference](https://github.com/macosforge/alac/tree/c38887c5c5e64a4b31108733bd79ca9b2496d987)

The registered implementation and independent fixtures derive from Mogball's retained decoder, first published in `db67ed99a` and restored from `a8a2e0dd3acf11e9aec66296d569c1103a82d1f4`. The FFmpeg decoder is copyright 2005 David Hammerton and licensed under LGPL-2.1-or-later. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/alac.c)
