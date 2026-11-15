# PCM and AIFF input packets

`packet.vive` chooses the raw PCM packet size and maps a seek timestamp to an aligned byte offset and the corresponding DTS. `read.vive` uses FFmpeg's AVIO and packet callbacks to read into an owned packet. `aiff/packet.vive` selects one compressed block or a block-aligned PCM request, then counts complete blocks in the bytes that arrived.

FFmpeg retains its short-read flag rule, which uses the requested size.

The `pcm-format` package installs the checked calls in `libavformat/pcm.c` and `libavformat/aiffdec.c`. IRCAM and other raw-PCM demuxers share the same packet reader. The C callers supply codec parameters, perform the AVIO seek, and expose FFmpeg's public stream and packet types.
