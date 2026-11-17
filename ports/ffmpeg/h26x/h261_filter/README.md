# H.261 motion-compensation loop filter

`--enable-libvive-h261-filter` replaces FFmpeg’s portable H.261 loop filter in both software encoding and decoding. Surface applies the separable three-tap filter to four luma and two chroma blocks. It preserves the vertical sums in 16-bit scratch until the horizontal pass rounds the result. The adapter passes the six blocks’ backing planes and signed strides from FFmpeg’s motion-compensation context. [Surface filter](filter.vive) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h261.c)

```sh
port=ports/ffmpeg/h26x/h261_filter
build=/tmp/vive-h261-filter
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$build/link/libvive_h261_filter.a"
```

On Apple M5 Max, 2,048 macroblocks matched the original pixel-for-pixel, including bytes surrounding each block and independently reversed luma or chroma strides. The registered codec produced eight identical streams and 64 matching decoded pictures at QCIF and CIF, two quantizers and both loop-filter settings.
