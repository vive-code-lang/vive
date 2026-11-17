# Sun/NeXT AU audio

Select `--enable-libvive-au` for the registered FFmpeg AU demuxer and muxer. The [Surface callbacks](format.vive) probe the input, parse annotations, open the audio stream, write its header and patch the data length when closing a seekable output. The [format tables](layout.vive) define the native descriptors, supported tags and the five annotation keys. FFmpeg owns the stream, its dictionary, the text buffer and AVIO.

Four distinct AU tags identify G.726. On input, each row records its bit width and block alignment. On output, the first matching row supplies the canonical tag. Other encodings use FFmpeg’s shared bits-per-sample API. Packet boundaries and timestamps use the [shared PCM packet reader and seek](../pcm/format/README.md). Output packets go through the [shared raw packet writer](../rawformat/encode). A non-seekable output retains the unknown-length marker. Seekable files do too when the final position reaches `INT32_MAX`.

Compare two builds of FFmpeg 8.1.1 with the AU, raw PCM and G.722/G.726 formats and codecs enabled. The first build supplies the independent upstream implementation.

```sh
python3 ports/ffmpeg/au/check.py /path/to/stock /path/to/surface --out /tmp/au-check
```

The runner checks packet bytes, flags, seek timestamps, metadata and compressed round trips through the public APIs. It also calls the registered callbacks with short AVIO reads, constrained native allocations and a sparse file on either side of the trailer threshold. The output directory contains the two callback traces and a structured result.
