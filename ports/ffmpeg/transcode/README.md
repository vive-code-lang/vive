# Video decoding and QOI encoding with `vive-ffmpeg`

The linked `vive-ffmpeg` reads the first video stream from a file or pipe and writes frames in display order. For raw output, select the stream's decoded pixel format (`rgb24` or `yuv420p`). For QOI output, supply a video that decodes to RGB24. Vive selects the stream, owns packets and frames across codec calls, and drains delayed pictures at EOF. The linked FFmpeg libraries supply the available demuxers and decoders. [Driver and failure behavior](driver.md)

## Build a linked client

The [Matroska stream copy](../remux/README.md), [Y4M encoder](../encode/README.md) and [MPEG-4 recoder](../recode/README.md) use the same build. From the repository root, [prepare the pinned FFmpeg 8.1.1 archive and Core exporter](../upstream/README.md#prepare-the-source-and-compiler). The `builtin` profile enables the `fd` protocol used for named files, the `pipe` protocol used for standard I/O, and the required codecs. Skip the first command if you already have this stock build. Keep the configured build directory, including its Makefile, source and archives. The client uses its link flags. [Link recipe](../upstream/avclient.py)

```sh
python3 ports/ffmpeg/upstream/media_build.py --profile builtin --mode stock
WORK=$(mktemp -d)
STOCK="$PWD/.research-cache/ffmpeg/vive-media-builtin/stock"
FFMPEG_BUILD="$STOCK"
APP="$WORK/client/vive-ffmpeg"
python3 ports/ffmpeg/build.py --ffmpeg-build "$FFMPEG_BUILD" --out "$WORK/client"
```

`STOCK` names the directory containing the original `ffmpeg` and `ffprobe` used for comparisons. If you built a [paired release](../upstream/media.md#build-and-compare), set `FFMPEG_BUILD` to its `vive` directory before building to exercise the registered providers. The client and diagnostic examples use these variables in the same shell. Build `vive` alongside `nativeC` in `core/` for the compiler ownership checks. The [standalone build](../README.md#build-and-run) has its own format-specific commands.

## Decode a clip

Generate a three-frame, 64 × 48 MPEG-4 clip with the stock encoder, decode it with both commands and compare the raw Y, U and V planes. At 8 bits per sample, each 4:2:0 frame occupies 4,608 bytes. A successful comparison is silent and the byte count is 13,824.

```sh
"$STOCK/ffmpeg" -v error -f lavfi -i testsrc2=size=64x48:rate=24 -frames:v 3 -c:v mpeg4 "$WORK/clip.mkv"
"$APP" -i "$WORK/clip.mkv" -pix_fmt yuv420p -f rawvideo "$WORK/vive.yuv"
"$STOCK/ffmpeg" -v error -i "$WORK/clip.mkv" -pix_fmt yuv420p -f rawvideo "$WORK/stock.yuv"
cmp "$WORK/vive.yuv" "$WORK/stock.yuv"
wc -c < "$WORK/vive.yuv"
```

For a native RGB24 movie, run `"$APP" -i input.mov -vf hflip -c:v qoi -f image2pipe frames.qoi-stream` to write a sequence of flipped QOI images. [QOI registration](../upstream/QOI.md) · [QuickTime Animation decoder](../upstream/qtrle.md) · [PNG input](../png_file.md)

## Input and output behavior

`-map 0:v:0` is the default. `-frames:v 0` creates an empty output for a valid video stream without reading any packets. A named output must be new unless `-y` is supplied. `-` selects stdin or stdout. The input demuxer determines whether that format can stream over stdin. Pixel format must match the decoded frame. [Checked driver and failure behavior](driver.md) · [How to build the paired FFmpeg libraries](../upstream/media.md)

`-vf hflip` reverses RGB24 pixels or the samples in each YUV420P plane. The chroma planes use their actual size, including on odd dimensions. The host walks the signed FFmpeg row strides and publishes a frame only after every checked row succeeds. With the filter omitted, raw output handles contiguous RGB without a copy. [Checked row](../hflip.vive) · [Command oracle](hflip_check.py)

`-c:v qoi -f image2pipe` encodes one self-contained QOI image per native RGB24 frame, including any pictures received during decoder flush. `-pix_fmt rgb24` is optional. The encoder reads visible rows directly from the decoder's backing buffer, respecting padding and negative strides. With `-vf hflip` it reads the filter’s packed RGB instead. The first accepted frame sets the stream’s dimensions and linear-color flag. Later transfer metadata does not change the flag, matching stock FFmpeg. [Checked encoder](../qoi.vive)

Stock FFmpeg can scale later pictures to the initial dimensions. This native-pixel profile rejects a dimension change before writing that picture. The host flushes each complete QOI packet before it receives another frame. A filter or encoder refusal leaves earlier completed images in the stream. A physical write error can leave a byte prefix.

The ordinary and sanitizer runs retained stock and Vive packet streams. The timed comparison decoded all 386 images independently and includes the raw process times. [QOI packet and failure checks](../results/transcode/qoi/) · [Whole-command measurements](../results/transcode/qoi/bench.md) · [Paired FFmpeg release](../results/combined/reverse/)

Numbered image input uses the range selected by FFmpeg’s `image2` demuxer. A pattern such as `frame-%02d.png` can feed a QOI pipe or a named output. Even at a one-frame limit, the command refuses to overwrite any existing image in that range through its name, a hard link, a symlink or redirected stdout. It preserves a missing image when output creation would fill a gap inside the range. [File and sequence regression cases](../io_alias_check.py)

The registered QTRLE and MPEG-4 fixtures exhausted the decoder’s input queue 22 times, including retries of the same packet. The MPEG-4 input had seven B-frames and produced its last picture after flush. The checked loop passed the stock byte comparisons, malformed input and physical sink cases, typed custody rejections, and injected host errors. [Functional and sanitizer results](../results/transcode/) · [Matched C control and timing](../authoring/transcode/)
