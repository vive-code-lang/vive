# Raw TAK demuxing

The registered header reader recognizes STREAMINFO, LAST_FRAME, encoder, MD5 and end metadata blocks. It checks CRCs through AVIO and the public IEEE 24-bit AVCRC table; an ordinary checksum error logs an error and continues, while FFmpeg's explode setting rejects the block. The reader transfers the padded STREAMINFO allocation into the stream only after the shared TAK parser accepts it. All other allocated blocks are released. [Header reader](reader.vive) · [AVIO and AVStream projections](host.h) · [Shared TAK parser](../common/header.vive)

A LAST_FRAME block records a 40-bit offset and a 24-bit extent relative to the end of the header. The checked packet reader stops there and requests at most 1,024 bytes per packet. Without this block it uses the shared raw reader and the caller's raw packet size. Seekable input also checks for APE tags and restores the audio position. [Raw packet reader](../../rawformat/demux/packet.vive) · [APE tags](../../ape/tags/read.vive)

Enable `--enable-libvive-tak-format` in the combined build. The independent API test compares the real FFmpeg demuxer, its packet contents and held references, allocator ownership, CRC diagnostics and AVIO failure behavior with and without metadata bounds. It uses a clean default FFmpeg 8.1.1 build and the original FATE sample.

```sh
python3 ports/ffmpeg/tak/format/check.py /path/to/stock /path/to/fate-suite/lossless-audio/luckynight-partial.tak
```

The upstream executable target is `fate-lossless-tak`. FFmpeg's original raw TAK demuxer is copyright Paul B Mahol and retains its LGPL terms.
