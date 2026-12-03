# Ogg demuxer

`--enable-libvive-ogg-demux` installs the Surface page, stream and packet workers in FFmpeg 8.1.1’s `ff_ogg_demuxer`. The reader scans for `OggS`, reads and checks the page checksum, admits logical streams and assembles laced packets across page boundaries. The registered packet callback delivers codec changes, metadata, timestamps, key flags and trimming side data. Duration scans and binary seeks save, reset and restore the reader and its stream buffers. Closing the demuxer releases its streams while previously returned packets retain their public references.

FFmpeg supplies AVIO, allocations, codec dispatch, its binary-seek service and the public stream and packet objects. The existing `--enable-libvive-ogglacing` option can provide the same lacing operations in the assembled demuxer. Its `oggdec.h` adds a field to `struct ogg_stream`, so builds selecting it compile the Ogg codec objects against that header as well.

The package uses the current Surface compiler and the registered FFmpeg builder. The public comparison uses stock FFmpeg to create its generated inputs and the upstream FATE mirror for chained metadata and video samples. It compares complete `ffprobe` packet bytes and public fields on files and pipes. The seek client exercises both public seek APIs and checks the bytes of a packet retained through the seek and close. [Package](../../upstream/packages/ogg_demux.py) · [Public comparison](check.py) · [Seek client](seek_probe.c)

For the registered FFprobe and FFmpeg comparisons, use the [paired build](../../libraries.md#choose-the-build)
and [FATE samples](../../upstream/fate/README.md#add-the-official-samples).
For a failure specific to one stream, check its [codec mapping](../codecs/README.md),
[FLAC mapping](../flac_mapping/README.md) or [Opus timestamps](../README.md#registered-ogg-opus-demuxer).
For a difference at a page boundary, use the [isolated lacing check](../lacing.md).
