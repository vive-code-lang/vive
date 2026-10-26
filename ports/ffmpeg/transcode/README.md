# Video decoding with `vive-ffmpeg`

The optional FFmpeg-linked build accepts an automatically detected local input, chooses its first video stream, and writes native RGB24 or YUV420P frames in display order. The checked Vive program drives demux, decoder submission, retry, receive and flush. FFmpeg supplies demuxers, native decoders and plane serialization. The plain standalone build keeps its format-specific commands and requires no FFmpeg libraries.

```sh
SUITE=.research-cache/ffmpeg/vive-media-twelve-builtin
PROGRAMS=.research-cache/ffmpeg/linked
(cd core && lake build nativeC)
python3 ports/ffmpeg/build.py --ffmpeg-build "$SUITE/vive" --out "$PROGRAMS"
"$PROGRAMS/vive-ffmpeg" -i input.mov -map 0:v:0 -pix_fmt rgb24 -f rawvideo video.rgb
cat faststart.mp4 | "$PROGRAMS/vive-ffmpeg" -i - -pix_fmt yuv420p -frames:v 3 -f rawvideo -
"$PROGRAMS/vive-ffmpeg" -i input.mov -vf hflip -pix_fmt rgb24 -f rawvideo flipped.rgb
```

`-map 0:v:0` is the default. `-frames:v 0` creates an empty output for a valid video stream without reading any packets. A named output must be new unless `-y` is supplied. `-` selects stdin or stdout. The input demuxer determines whether that format can stream over stdin. Pixel format must match the decoded frame. [Checked driver and failure behavior](driver.md) · [How to build the paired FFmpeg libraries](../upstream/media.md)

`-vf hflip` reverses RGB24 pixels or the samples in each YUV420P plane. The chroma planes use their actual size, including on odd dimensions. The host walks the signed FFmpeg row strides and publishes a frame only after every checked row succeeds. With the filter omitted, the original output path still handles contiguous RGB without a copy. Pixel conversion, general filter graphs, timestamp resampling and video encoding are outside this profile. [Checked row](../hflip.vive) · [Command oracle](hflip_check.py)

The registered QTRLE and MPEG-4 fixtures exhausted the decoder’s input queue 22 times, including retries of the same packet. The MPEG-4 input had seven B-frames and produced its last picture after flush. The checked loop passed the stock byte comparisons, malformed input and physical sink cases, typed custody rejections, and injected host errors. [Functional and sanitizer results](../results/transcode/) · [Matched C control and timing](../authoring/transcode/)
