# LCEVC parser

The registered LCEVC parser accepts Annex B and length-prefixed packets.
[framing.vive](framing.vive) carries start codes across input boundaries.
[parser.vive](parser.vive) reads LVCC extradata, combines access units and
selects picture NALs. [metadata.vive](metadata.vive) reads sequence profiles,
pixel formats, preset resolutions and custom dimensions. A malformed later
block preserves metadata from earlier blocks in the same NAL.

FFmpeg supplies its public buffers and parser context, the shared NAL splitter,
and its pixel format and resolution tables. The provider links the common
splitter into a build that enables only the LCEVC parser.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.lcevc_parser.build /tmp/lcevc/link
python3 ports/ffmpeg/h26x/lcevc_parser/check.py "$STOCK_BUILD" /tmp/lcevc/link/libvive_lcevc_parser.a "$FATE_SAMPLES/lcevc/8bit_2D.lcevc" "$FATE_SAMPLES/lcevc/8bit_2D_vui.lcevc" --registered "$SURFACE_BUILD"
```

Both builds must have `--enable-parser=lcevc`. The Surface build also needs
`--enable-libvive-lcevc-parser` and the provider's include and library paths.
The check compares per-block error returns and metadata, then uses
`av_parser_parse2` to compare packet bytes, consumption and frame metadata
across split start codes, complete frames, all four LVCC lengths and drains.
