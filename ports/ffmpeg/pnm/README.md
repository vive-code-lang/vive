# Netpbm image codecs

## Registered FFmpeg codecs

FFmpeg’s PBM, PGM, PPM, PAM, PGMYUV, PFM and PHM codecs and its incremental PNM parser use checked Surface workers with `--enable-libvive-pnm`. The workers parse P1–P7 and the float variants, normalize integer samples, transpose RGB between packed and planar storage, convert half precision, and choose the packet boundary for partial and concatenated images. The adapters bind signed FFmpeg frame strides and packet buffers. FFmpeg publishes stream parameters and allocates packets and frames. Its scanner and the host C library supply the public decoder’s floating scale conversion and the encoder’s locale-dependent scale spelling. [Header and packet boundaries](header.vive) · [Frame layout](layout.vive) · [Decode](decode.vive) · [Encode](encode.vive)

Use the FFmpeg 8.1.1 source archive pinned by the upstream build. The differential suite exercises registered codecs through files, pipes and public libavcodec calls. It compares packet bytes, pixels, refusal statuses, parser consumption and stream state at each chunk size, plus native floating values and exception flags in all four rounding modes.

```sh
python3 ports/ffmpeg/pnm/build.py stock --out "$build" --archive "$archive"
python3 ports/ffmpeg/pnm/build.py vive --out "$build" --archive "$archive"
python3 ports/ffmpeg/pnm/registered_check.py "$build"
```

## Standalone P1–P6 command

The standalone image command decodes plain P1, P2 and P3 and raw P4, P5 and P6. It encodes the three raw formats.

The Vive module parses dimensions and samples, packs bits per row and performs the sample normalization used in FFmpeg 8.1.1. The standalone reader uses FFmpeg-compatible packet boundaries for concatenated images and can publish a frame before pipe EOF. P7 PAM has a separate checked implementation and shares the text scanner. [Packet streams and replay](packets.md) · [Strict single-image source](pnm.vive) · [Shared scanner](text.vive) · [PAM formats](../pam/README.md)

| Codec | Raw pixel layouts |
|---|---|
| PBM | `monow`, packed most significant bit first with 1 for black |
| PGM | `gray`, `gray16be` |
| PPM | `rgb24`, `rgb48be` |

```sh
vive-ffmpeg -f image2pipe -c:v pgm -i input.pgm -pix_fmt gray16be -f rawvideo pixels.raw
vive-ffmpeg -f rawvideo -pix_fmt rgb24 -video_size 13x9 -i pixels.raw -c:v ppm -f image2pipe output.ppm
```

`pnm_info` reports the image type, dimensions, MAXVAL, first raster byte and output size. It checks that enough source bytes remain for the declared dimensions before the caller allocates the output. `pnm_decode` may write a prefix on sample error. The CLI opens its destination after a complete decode. The direct ABI handles one image. [Native declarations](codec.h)

The pinned plain reader and raw reader compute rounding differently. For MAXVAL 14, sample 7 decodes to 128 from P2 and 127 from P5. For MAXVAL 254, the pinned binary reader can round a valid maximum to 256, which narrows to zero in its 8-bit output. Vive preserves this behavior. The oracle exercised every legal eight-bit MAXVAL/sample pair in gray and RGB, including the endpoints. [Test driver](check.py) · [Recorded observations](results.json)

At the single-image checkpoint, the strict decoder matched independent expectations on 85 authored images. Stock agreed on 81. Four cases distinguish the Netpbm text rules from the pinned parser’s treatment of whitespace or comments. The direct decoder also refuses malformed binary samples above MAXVAL. Stock accepted some of those malformed packets. The checked encoders produced stock-identical bytes on all 85 inputs. The public commands were exercised with files and pipes, including existing output preservation on refusal. [PBM specification](https://netpbm.sourceforge.net/doc/pbm.html) · [PGM specification](https://netpbm.sourceforge.net/doc/pgm.html) · [PPM specification](https://netpbm.sourceforge.net/doc/ppm.html)

