# Video decoding and QOI encoding with `vive-ffmpeg`

For the tested codec boundaries, see [QOI registration](../upstream/QOI.md), [QuickTime Animation decoder](../upstream/qtrle.md), and [PNG input](../png_file.md). The FFmpeg-linked command still relies on the configured upstream decoder for each selected input.

The optional FFmpeg-linked build accepts an automatically detected local input, chooses its first video stream, and writes frames in display order. It can emit raw RGB24 or YUV420P, or encode native RGB24 as a sequence of QOI images. The checked Vive program drives demux, decoder submission, retry, receive and flush. FFmpeg supplies demuxers and native decoders. The plain standalone build keeps its format-specific commands and requires no FFmpeg libraries.

```sh
SUITE=.research-cache/ffmpeg/vive-media-twelve-builtin
PROGRAMS=.research-cache/ffmpeg/linked
(cd core && lake build nativeC)
python3 ports/ffmpeg/build.py --ffmpeg-build "$SUITE/vive" --out "$PROGRAMS"
"$PROGRAMS/vive-ffmpeg" -i input.mov -map 0:v:0 -pix_fmt rgb24 -f rawvideo video.rgb
cat faststart.mp4 | "$PROGRAMS/vive-ffmpeg" -i - -pix_fmt yuv420p -frames:v 3 -f rawvideo -
"$PROGRAMS/vive-ffmpeg" -i input.mov -vf hflip -pix_fmt rgb24 -f rawvideo flipped.rgb
"$PROGRAMS/vive-ffmpeg" -i animation.mov -vf hflip -c:v qoi -f image2pipe - > frames.qoi-stream
```

`-map 0:v:0` is the default. `-frames:v 0` creates an empty output for a valid video stream without reading any packets. A named output must be new unless `-y` is supplied. `-` selects stdin or stdout. The input demuxer determines whether that format can stream over stdin. Pixel format must match the decoded frame. [Checked driver and failure behavior](driver.md) · [How to build the paired FFmpeg libraries](../upstream/media.md)

`-vf hflip` reverses RGB24 pixels or the samples in each YUV420P plane. The chroma planes use their actual size, including on odd dimensions. The host walks the signed FFmpeg row strides and publishes a frame only after every checked row succeeds. With the filter omitted, raw output handles contiguous RGB without a copy. [Checked row](../hflip.vive) · [Command oracle](hflip_check.py)

`-c:v qoi -f image2pipe` encodes one self-contained QOI image per native RGB24 frame, including any pictures received during decoder flush. `-pix_fmt rgb24` is optional. The encoder reads visible rows directly from the decoder's backing buffer, respecting padding and negative strides. With `-vf hflip` it reads the filter’s packed RGB instead. The first accepted frame sets the stream’s dimensions and linear-color flag. Later transfer metadata does not change the flag, matching stock FFmpeg. [Checked encoder](../qoi.vive)

Stock FFmpeg can scale later pictures to the initial dimensions. This native-pixel profile rejects a dimension change before writing that picture. The host flushes each complete QOI packet before it receives another frame. A filter or encoder refusal leaves earlier completed images in the stream. A physical write error can leave a byte prefix.

The ordinary and sanitizer runs retained stock and Vive packet streams. The timed comparison decoded all 386 images independently and includes the raw process times. [QOI packet and failure checks](../results/transcode/qoi/) · [Whole-command measurements](../results/transcode/qoi/bench.md) · [Paired FFmpeg release](../results/combined/reverse/)

Numbered image input uses the range selected by FFmpeg’s `image2` demuxer. A pattern such as `frame-%02d.png` can feed a QOI pipe or a named output. Even at a one-frame limit, the command refuses to overwrite any existing image in that range through its name, a hard link, a symlink or redirected stdout. It preserves a missing image when output creation would fill a gap inside the range. [File and sequence regression cases](../io_alias_check.py)

The registered QTRLE and MPEG-4 fixtures exhausted the decoder’s input queue 22 times, including retries of the same packet. The MPEG-4 input had seven B-frames and produced its last picture after flush. The checked loop passed the stock byte comparisons, malformed input and physical sink cases, typed custody rejections, and injected host errors. [Functional and sanitizer results](../results/transcode/) · [Matched C control and timing](../authoring/transcode/)
