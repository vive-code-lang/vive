# Find the library or container behind a media operation

Follow one item through the pipeline. A demuxer reads the container and
delivers encoded packets. A bitstream filter can rewrite packets before a
muxer writes them. A decoder produces frames, which can go through a filter
graph, scaler or resampler before encoding. For example, a timestamp
difference on a stream copy is visible at the packet boundary. A changed
pixel after scaling is visible at the frame boundary. Start the comparison
at the first boundary where the outputs differ. [Codec guide](codecs.md) ·
[Command guide](README.md#find-a-command-or-component)

## Choose the component

| What to inspect | Start here |
| --- | --- |
| Which input protocol, demuxer or output format was selected? | [Format registration, probing, seeking and muxing](avformat/README.md) · [URL protocols and I/O](avformat/protocols/README.md) |
| Which device supplied a frame or played a sample? | [Device backends and host requirements](avdevice/README.md) |
| What happened to packet bytes, timestamps or side data? | [Packet ownership, codec parameters and worker threads](avcodec/README.md) · [Bitstream filters](bsf/README.md) |
| Does an option, buffer or frame behave differently for several codecs? | [Shared FFmpeg utilities](avutil/README.md) · [Option providers](avutil/OPTIONS.md) |
| Which format or frame did a graph deliver to a filter? | [Filter graphs, sources and sinks](avfilter/README.md) |
| How did samples change between input and output? | [Channel mixing and sample rate conversion](swresample/README.md) |
| How were planes, colors or dimensions converted? | [Image scaling and pixel formats](swscale/README.md) |

## Choose the container

| Format | Guides |
| --- | --- |
| Matroska and WebM | [Demuxing and registered Matroska paths](matroska/README.md) · [Standalone muxer](mkv_mux/README.md) |
| MOV and MP4 | [Track metadata, samples and timing](mov/README.md) |
| Ogg | [Pages, lacing and codec packets](ogg/README.md) |
| WAVE and Wave64 | [Standalone WAVE I/O](wave/README.md) · [Registered WAVE](wav/README.md) · [WAVEFORMAT fields](waveformat/README.md) · [Wave64](w64/README.md) |

For another format, look up its public name in the [registration
inventory](results/inventory.md) and inspect its [provider
declaration](upstream/packages/). The inventory records one configuration.
Use the report from your build to identify the providers present locally.

## Choose the build

For a standalone command, follow its [build instructions](README.md#build-and-run).
For a registered library, use the [paired build](upstream/media.md#build-and-compare)
or a focused build from the component guide. For example, the
[codec thread check](avcodec/threads/README.md) builds both sides with just
the components its tests need. Keep each build's source tree and installed
provider libraries in place for client linking.

After the paired build, run from the Vive root with `OUT` set to the directory
that contains `stock/` and `vive/`. Use these paths in the component checks.

```sh
STOCK="$OUT/stock"
CHECKED="$OUT/vive"
WORK=$(mktemp -d)
```

## Compare a public C client

For example, with the `avpacket` provider enabled in the checked build, run
the same packet client against both sets of libraries.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avcodec/packet/check.c \
  --stock "$STOCK" --vive "$CHECKED" --work "$WORK/packet"
```

The driver links `check-stock` and `check-vive` in `$WORK/packet` using each
build's FFmpeg link settings. It prints the number of matching stdout bytes
if both clients succeed and their transcripts agree. This client checks
packet references, side data, timestamps, dictionaries and queues. Run
`make -C "$CHECKED" fate-avpacket` for FFmpeg’s packet assertions. For
other components, use their own client with the same driver where indicated.
The driver accepts `--argument VALUE` to pass the same argument to both
executables. A mode designed to test a fix to an upstream defect may be
specific to the checked executable. [AVPacket checks](avcodec/packet/README.md) ·
[Comparison driver](avutil/compare_client.py)

To verify a provider was linked, inspect its caller in the
[build report](upstream/media.md#provider-delivery). To verify a request
reached it, use a component trace or inject an observable refusal at the
worker. For providers with an observer, the [capture and replay
workflow](../observations.md#capture-an-ffmpeg-operation) reports the first
differing field and saves the input.
