# VVC parser

The registered VVC parser frames Annex B picture units and joins them into
access units. [framing.vive](framing.vive) carries the start-code window across
input calls and computes picture order using the previous temporal-layer-zero
picture. [picture.vive](picture.vive) selects the picture header, slice, PPS and
SPS, classifies picture type, and publishes the cropped dimensions, pixel format
and timing. [parser.vive](parser.vive) owns buffering, flush, CBS fragment reset
and packet transfer. FFmpeg's H.266 Coded Bitstream reader supplies the
decomposed parameter sets and slice headers.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_parser.build /tmp/vvc-parser/link
python3 ports/ffmpeg/h26x/vvc_parser/check.py "$STOCK_BUILD" /tmp/vvc-parser/link/libvive_vvc_parser.a "$FATE_SAMPLES" --registered "$SURFACE_BUILD"
```

The stock build needs the VVC parser, decoder, raw demuxer, rawvideo encoder,
scale filter and framecrc muxer. Configure the Surface build with the same
components and `--enable-libvive-vvc-parser`. The check exercises POC wrap,
half-period ties, explicit cycles and retained state across temporal and
spatial layers. Public parser histories include fragmented input, complete
packets, malformed extradata and drains. The FATE comparison uses the pinned
upstream VVC conformance list and its original frame references.
