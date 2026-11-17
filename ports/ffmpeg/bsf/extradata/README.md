# Extract and remove packet extradata

The `bsf-extradata` package installs FFmpeg's registered `extract_extradata` and `remove_extra` filters. Enable it with `--enable-libvive-bsf-extradata` when configuring FFmpeg 8.1.1.

The checked prefix scanner implements the MPEG-1/2, MPEG-4, AVS2/3, CAVS, VC-1, H.264 and HEVC start-code rules. AV1 removal uses the shared Vive OBU header reader and stops at the first frame or frame header. Frequency selection preserves FFmpeg's keyframe, non-keyframe and all-packet modes. [Prefix scanner](prefix.vive)

Extraction uses FFmpeg's shared AV1 and H.26x packet splitters. Their NAL and OBU records carry borrowed byte ranges, RBSP views and emulation-prevention positions. Vive classifies those records, measures and assembles configuration in stream order, chooses zero-copy slicing or packet replacement, and handles parser, allocation and publication failures. For LCEVC, it separates configuration blocks from picture blocks inside each NAL while copying the original escaped payload bytes. The adapter allocates FFmpeg buffers, publishes packet side data and releases native references. [Extraction](extract.vive) [Metadata and LCEVC blocks](units.vive) [FFmpeg adapter](extract_adapter.h)

Run the public client against stock and checked static FFmpeg builds from the repository root.

```sh
python3 ports/ffmpeg/bsf/extradata/check.py --stock "$STOCK" --vive "$VIVE" --work "$WORK"
```

The client checks packet bytes, `AV_PKT_DATA_NEW_EXTRADATA` contents and order, reference identity, properties, ownership after context destruction, backpressure, drain, flush and recovery after allocation failure. Its 140 contexts cover all 12 registered extraction codec IDs, including retained H.264 and AV1 media. Each build returns 280 checked packet observations. [Cases](check.py) [Public client](client.c)
