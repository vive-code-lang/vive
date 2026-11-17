# Streaming static PNG encoder

The native FFmpeg encoders also write ancillary metadata and select APNG difference frames and disposal methods. [Registered headers and animation](png_images/write/README.md)

See [static PNG decoding](png_file.md) for the reverse command, [APNG](apng/CLI.md) for animation, and [the upstream PNG integration](upstream/png.md) for the separate FFmpeg build.

The encoder writes one static PNG from a caller-owned rawvideo frame. It
accepts the ten input formats advertised by FFmpeg 8.1.1's PNG encoder.
Samples have the byte order specified by their rawvideo format.

| PNG color type | Rawvideo formats |
| --- | --- |
| Grayscale | `monob`, `gray`, `gray16be` |
| Grayscale and alpha | `ya8`, `ya16be` |
| Truecolor | `rgb24`, `rgb48be` |
| Truecolor and alpha | `rgba`, `rgba64be` |
| Indexed | `pal8` |

`pal8` stores one byte per pixel followed by 256 native-order ARGB words.
Other 16-bit formats store samples in big-endian byte order. A packed
monochrome row starts at a fresh byte. The input length must match one
frame exactly.

The standalone command can write an Adam7 PNG from raw RGBA input.

```sh
python3 ports/ffmpeg/build.py --out /tmp/vive-png
/tmp/vive-png/vive-ffmpeg -f rawvideo -pixel_format rgba -video_size 257x91 -i frame.rgba \
  -c:v png -pred mixed -flags +ildct -f image2pipe frame.png
```

## Encoding

Vive validates the dimensions, frame length, color layout and filter choice
before any output. It writes IHDR, the default rawvideo physical aspect ratio,
and the palette and transparency chunks when applicable. It computes Adam7
geometry independently for each pass, resets the previous row at each pass
boundary, and selects only the source pixels belonging to that pass. When
interlacing monochrome data, it repacks bits from the left and zeroes the
last byte's unused bits. [Checked file and row encoder](png_encode.vive)

Filters are None, Sub, Up, Average and Paeth. Mixed mode tries all five and
minimizes the sum of absolute signed residual bytes, including the filter
byte in the score. The first filter wins a tie. As in FFmpeg, a pass's first
row uses Sub for any nonzero requested predictor. Monochrome uses None.
[Checked filters](png_encode_filter.vive) · [Pinned FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pngenc.c)

The C host passes each checked row to one zlib stream and writes each IDAT
as the compressor fills a 4,096-byte payload. Vive writes each chunk's
length, type and CRC32. The host keeps a current row, a previous row, and
one filtered row. It writes each completed chunk directly to the output,
including non-seekable pipes.
The caller supplies the entire raw frame, which allows Adam7 passes to
revisit earlier source rows. An I/O error after output starts can leave a
prefix on the stream. [Stream writer](png_output.c) · [C API](png_output.h)

The frame limit is 67,108,864 pixels. APNG, frame sequences, metadata side
data, custom density and compressor options are outside this encoder. The
registered decoder has a separate implementation boundary. [Registered PNG
decoder](upstream/png.md)

## Reproduce

```sh
python3 ports/ffmpeg/png_encode_check.py --reference STOCK_FFMPEG \
  --native-c NATIVE_C --cli VIVE_FFMPEG --fate-images FATE_IMAGES \
  --sanitize --report png-encoder-checks.json
```

The check compares independently generated filtered rows to inflated IDATs
from both encoders. It verifies chunk CRCs and metadata, decodes the generated
PNGs with stock FFmpeg, and checks those pixels against the original frames
through stock rawvideo conversion. The matrix includes every predictor in
ordinary and Adam7 mode, narrow passes, multiple IDATs, truncated or
oversized frames, allocation refusal and sink failure. Pass `--cli VIVE_FFMPEG`
to run the same frames through the command's input and output pipes.
On macOS, the 130 generated images and all 78 FATE encodes matched stock
byte-for-byte. The 39 ordinary encodes reproduced their original FATE files.
[Fixture and oracle driver](png_encode_check.py) · [macOS results](results/png/standalone/png_encode-macos.json)
