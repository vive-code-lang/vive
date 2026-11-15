# Streaming native FLAC input

For executable decoding commands and the tested precision matrix, see [FLAC decoding](flac_decode.md). For encoding, see [FLAC output](flac_output.md).

The standalone command reads native FLAC one packet at a time from files or pipes. It can publish the first decoded PCM frame while a writer still holds stdin open. Its checked reader walks the actual subframe fields to find the end of the packet, so a sync word inside PCM or Rice data does not split the frame. The optional upstream libavcodec callback still accepts packets from its caller. [Checked packet reader](flac_stream.vive) · [Standalone I/O adapter](flac_stream.c) · [Registered decoder](upstream/flac.md)

STREAMINFO supplies the block bound, channels, rate, depth and declared sample count. Each following metadata block carries its own 24-bit byte length. The adapter discards unused payloads in chunks and retains a Vorbis comment only while the checked layout reader examines it. Zero declared samples means the count is unknown. The standalone command reads to physical EOF and rejects a nonzero declared count that disagrees with the decoded sample count. [Metadata and frame-header checks](flac_framing.vive) · [Speaker layouts](flac_layout.vive)

For each packet, the caller starts with a zeroed 128-byte state and supplies successively longer prefixes of that packet. The scanner tracks its bit cursor, current channel and any unfinished residual partition. Constant and verbatim samples, warm-ups, LPC coefficients and escaped residuals have known widths. For Rice and wasted-bits prefixes, the ordinary resumable unary reader keeps the number of zeros already consumed. The scanner checks the padding and frame CRC before returning the exact packet length. A short prefix returns a safe lower bound for the next read. Invalid syntax or a bad CRC leaves both result words unpublished. [Bit reader](../../core/std/bit_reader.vive) · [Frame reconstruction and sample bounds](flac.vive)

The host owns the current packet and one reusable PCM buffer. A successful pull lends its PCM until the next pull or close. The standalone raw-output path flushes each completed frame to a pipe. A later bad packet leaves that frame's PCM unpublished, while earlier raw frames remain available. WAVE output is deferred until the whole input has passed. A composing native caller can stop at the declared sample count and use the same raw descriptor for a successor because the reader's lower bounds never extend beyond the current packet. [Host interface](flac_stream.h) · [Allocator-denial and descriptor-handoff results](results/flac/stream-reader.json) · [Host probe replay](flac_stream_host_check.py)

## Comparison with pinned FFmpeg

Two actual registered encoders produced 65,535-sample blocks followed by a one-sample block. For the noisy 8-channel, 32-bit input, the first packet was 2,097,138 bytes. For both producers, the pinned FFmpeg raw parser returned zero packets even though direct stock AVCodec and Xiph recovered the complete original PCM. On a separate 138-byte valid verbatim frame, stock raw parsing split the packet at a header-like sequence inside the samples, returning extents 26 and 112. The checked scanner returned the original 138-byte extent. Its corpus includes an inner frame with a valid header and CRC, preceded by a prefix whose CRC also matches. [Recorded real packets, observed raw-parser behavior and publish/refuse cases](results/flac/stream-packets.json) · [Pinned FLAC parser](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flac_parser.c#L753)

Replay with a stock/hybrid registered encoder pair built from the FLAC encoder instructions. The checker creates the maximum-block streams using the public encoders, decodes their actual AVPackets through stock, and calls Xiph on both complete files. It also exercises malformed input, short destination views, coalesced frames, variable block headers, escaped partitions and a live pipe with only its first packet available. [Registered encoder build](upstream/flac_encode.md) · [Replay script](flac_stream_check.py)

```sh
python3 ports/ffmpeg/flac_stream_check.py --registered "$REGISTERED_BUILDS" \
    --xiph "$XIPH_FLAC" --native-c "$NATIVEC" --cli "$VIVE_FFMPEG" \
    --report stream-packets.json
```
