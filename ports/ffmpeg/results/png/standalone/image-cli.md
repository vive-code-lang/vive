# Standalone PNG and QOI input

Build the standalone executable and decode one static RGB8 or RGBA8 PNG to tightly packed RGBA. Either input or output may be `-` for a pipe. Add `-y` to replace an existing output file.

```sh
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/vive
.research-cache/ffmpeg/vive/vive-ffmpeg -f image2pipe -i image.png -pix_fmt rgba -f rawvideo image.rgba
cat image.png | .research-cache/ffmpeg/vive/vive-ffmpeg -f image2pipe -c:v png -i - -pix_fmt rgba -f rawvideo - > image.rgba
```

The command selects the decoder from the file contents. Putting `-c:v png` or `-c:v qoi` before `-i` requires that codec. Each image is decoded before the command opens its output. A malformed image therefore produces no stdout bytes and preserves an existing named destination even with `-y`.

All 13 upstream QOI FATE images matched stock FFmpeg 8.1.1 when read from files and pipes. The same executable encoded each RGBA result back to QOI and stock decoded the original pixels. An 842-byte PNG named `pixels.qoi` decoded to 1,048,576 RGBA bytes. Forcing the wrong input codec in either direction failed on files and stdout. [Cross-codec results](image-cli.json) · [Replay](../../../image_cli_check.py)

This standalone build also passed 76 audio comparisons, 26 audio refusals, 24 FLAC input comparisons, both FLAC truncation checks, and seven YUV4MPEG2 streams covering 83 frames. FFmpeg 8.1.1 and libFLAC 1.5.0 decoded six standalone FLAC output cases. The live pipe produced a 42-byte header and its first complete 4,096-sample frame before input EOF. [Audio checks](../../../check.py) · [FLAC input](../../../flac_cli_check.py) · [FLAC output](../../../flac_output_check.py) · [YUV4MPEG2](../../../y4m_check.py)
