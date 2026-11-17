# Shorten

The registered SHN demuxer reads FFmpeg's padded probe window and uses the shared raw stream and packet callbacks. The decoder supports the version-0 fixed header and versioned fields, verbatim WAVE and AIFF headers, U8 and S16 planes, fixed and quantized LPC predictors, changes in block size and bit shift, and incremental packet buffering. A NIST SPHERE container can supply the stream fields instead of an embedded header. [Probe](format/probe.vive) · [Packet lifecycle](decoder/frames.vive) · [Header](decoder/header.vive) · [Predictors](decoder/samples.vive) · [Shared raw demuxing](../rawformat/demux/README.md)

Enable `--enable-libvive-shorten-decode`, `--enable-libvive-shorten-format` and `--enable-libvive-raw-demux` in the combined FFmpeg build. The codec adapter borrows AVBuffers, attaches decoder allocations to the native codec context and maps diagnostics to FFmpeg errors. Surface owns the command loop, packet consumption, channel prediction and frame publication. [Commands](decoder/commands.vive) · [Rice reader](rice.vive) · [AVCodec adapter](decoder/shorten_registered.h)

Run the registered API tests against a configured default FFmpeg 8.1.1 build. Both branches use that build's actual compiler and platform link flags.

```sh
python3 ports/ffmpeg/shorten/check.py /path/to/stock /path/to/fate-suite/lossless-audio/luckynight-partial.shn
python3 ports/ffmpeg/shorten/windows.py /path/to/stock /path/to/fate-suite/lossless-audio/luckynight-partial.shn
```

The first test compares PCM, retained AVFrames and packets, fragment consumption, errors, and allocator ownership through the direct callbacks and public APIs. The second compares the native Rice value and bit cursor across padded and physically short input windows. The official executable target is `fate-lossless-shorten`. Its truncated recording returns 1,586,176 decoded PCM bytes and the same one-byte overread diagnostic as FFmpeg.

Pass `--ldc /path/to/sph2pipe/test` to the first test for the original mono and stereo speech recordings. FFmpeg 8.1.1 decodes the four linear PCM recordings and reports `unknown audio type` on the two embedded µ-law Shorten variants. [LDC speech suite](https://github.com/robd003/sph2pipe/tree/4488d68d6761f02659bc56e90d3635773255f8a6/test)

Mogball authored the original registered decoder and demuxer at `6765176b9` and `d0a2049c8`. The FFmpeg-derived code retains its LGPL terms.
