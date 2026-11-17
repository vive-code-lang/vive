# EVC codec parser

The registered EVC parser accepts length-prefixed pictures and reads an EVC configuration record when a codec context supplies one. Surface dispatches parameter sets and slices, publishes picture dimensions, cropping, pixel format, frame rate and picture order, and returns accepted input buffers without a copy. FFmpeg supplies the parser structures, pixel-format enumeration, rational reduction and logging. [Parser](parser.vive) · [Native bindings](evc_parser_adapter.h) · [Pinned original](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/evc_parser.c)

On M5 Max, 2,453 calls through `av_parser_parse2` matched the original parser across 883 histories, including all 677 diagnostics. The controls exercise the upstream Akiyo stream, cropped and uncropped dimensions, 24 native pixel formats plus an unsupported bit depth, rational frame rates, parameter-set reuse, malformed lengths and partial configuration arrays. The selected binary also passed `fate-lavf-fate-evc.mp4`.

```sh
port=ports/ffmpeg/h26x/evc_parser
build=/tmp/vive-evc-parser
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$samples/evc/akiyo_cif.evc"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```
