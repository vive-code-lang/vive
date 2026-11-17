# Registered PNG and APNG decoding

The FFmpeg 8.1.1 PNG and APNG callbacks use checked Vive for chunk lengths and optional CRC checks, header and native pixel-format selection, compressed/plain text, ImageMagick EXIF profiles, palette and transparency chunks, color and HDR metadata, scanline predictors, Adam7 row placement and partial image handling. The APNG decoder consumes global extradata and per-frame fcTL, IDAT and fdAT chunks. Its checked workers apply source or straight-alpha over blending, previous/background disposal and the packed-sample expansion order used by FFmpeg. The PNG delta path adds bytes from a compatible predecessor. [Packet framing and formats](wire.vive) · [Text](text.vive) · [Raster](raster.vive) · [Compositing](canvas.vive)

FFmpeg owns AVFrame references and progress synchronization, allocation, dictionaries, platform zlib inflation, and its color-primary and EXIF APIs. The existing standalone PNG and APNG commands have separate file-level interfaces. [Static file decoder](../../png_file.md) · [Standalone APNG](../../apng/README.md)

Enable `--enable-libvive-png-decoder` in the patched native build. The image comparison decodes the upstream PNG and APNG samples and generated depth, transparency, interlace and animation cases to native pixels. The packet observer supplies compressed data and APNG extradata directly to the public AVCodec API. It compares frame bytes, metadata, error outcomes, signed strides, allocation refusals, CRC modes, damaged images, delta frames, MNG LOCO and packed formats.

```sh
python3 ports/ffmpeg/png_images/decode/check.py --stock-build "$STOCK" --checked-build "$CHECKED" \
  --samples "$FATE_SAMPLES" --out "$WORK/png-images"
python3 ports/ffmpeg/png_images/decode/packets.py --stock-build "$STOCK" --checked-build "$CHECKED" \
  --link "$LINK" --out "$WORK/png-packets"
```

[Build](build.py) · [FFmpeg patch](ffmpeg.patch) · [Packet observer](observe.c)
