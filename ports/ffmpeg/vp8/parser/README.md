# VP8 packet headers

The registered `vp8` parser uses the Surface reader to classify frame tags and extract keyframe dimensions. A bad profile preserves all prior metadata. A short keyframe or a bad sync code still publishes its frame type and profile while preserving the previous dimensions. FFmpeg returns the original packet and reports invalid profile and sync values through its logger. [Header reader](frame.vive) · [FFmpeg adapter](vp8_parser_adapter.h)

Compare successive parser calls through two static FFmpeg 8.1.1 builds. Optional VP8 IVF files add their original packets to the malformed and truncated header cases.

```sh
python3 ports/ffmpeg/vp8/parser/check.py "$STOCK_BUILD" "$VIVE_BUILD" "$FATE_SAMPLES/vp8/sintel-signbias.ivf"
```
