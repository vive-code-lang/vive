# Container I/O in libavformat

When two FFmpeg builds disagree on a file, start with the earliest observable difference. The URL protocol delivers bytes, the format probe selects a demuxer, and the demuxer produces packets with stream metadata. A decoder consumes those packets. For output, the muxer writes the container through buffered I/O. The guides below identify which steps call checked Vive code and which depend on an FFmpeg callback, codec or external library.

## Find the caller

| What differs? | Where to look |
| --- | --- |
| Available schemes, connection, short read or seek | [URL protocols](protocols/README.md), [transport lifetime](protocols/url_context/README.md) and [buffered AVIO](protocols/aviobuf/README.md). The URL callback can observe a short read that AVIO satisfies with a second call. |
| Chosen format or codec | [Format selection](registry/README.md) scores the filename, MIME type and buffered prefix. After probing, the demuxer can read those bytes again. |
| Construction or release of a stream or stream group | [Format context](context/README.md) covers child classes, partial initialization and allocation refusal. |
| First packet, timestamps, stream parameters or chapter duration | [Stream discovery and packet delivery](demux/README.md) traces opening, parsing, queuing and release. [Seeking](seek/README.md) covers both the timestamp index and the first packet after a seek. |
| Fields in the container | [ID3 tags](id3/README.md), [AVC configuration](avcc/README.md), [NAL framing](format_nal/README.md), [Dolby Vision in MPEG-TS](dovi_ts/README.md), [HDR metadata](video_hdr/README.md), [MOV color](mov_color/README.md), [MOV stereo](mov_stereo/README.md), [Matroska stereo](matroska_stereo/README.md) and spherical [input](spherical/README.md) or [output](spherical_mux/README.md). |
| Segment name, playlist, timeline or packet cut | [HLS, DASH and segment muxing](adaptive/README.md). |
| RTP payload, packet order or sender report | [RTP muxer](rtp_mux/README.md) and [RTP demuxer](rtp_demux/README.md) handle packetization and timing. The [RTP URL protocol](protocols/rtp/README.md) handles datagram transport. |
| A particular format | [ADX and AHX](adx/README.md), [Argonaut CVG](cvg/README.md), [GENH, MSF, MUSX and RSD](game_audio/README.md), [FSB and RedSpark](game_banks/README.md), [PlayStation audio](psx/README.md) or [VC-1 test streams](vc1_test/README.md). Find other containers in the [library guide](../libraries.md). |

## Try a comparison

For a small check from source, [build the local URL protocols](protocols/README.md#compare-local-urls). The test reads generated files and copies a five-byte data URI through both FFmpeg commands. For an existing paired build, [compare format contexts](context/README.md#compare-the-public-constructors) after an edit. Follow the component guide for the inputs to its public API test. A provider listed in the build identifies code available in that configuration. The test identifies the path its input exercised.
