# Ogg FLAC

This component reads, writes and multiplexes version-1 Ogg FLAC on files or pipes. It can return the native FLAC stream, decoded interleaved PCM, or individual encoded frames with their serial, sample timestamp, duration and page granule. A caller can select a FLAC stream even if an Opus stream occupies the first physical track. The checked FLAC decoder produces left-aligned S16LE up to 16 bits and left-aligned S32LE for wider samples. [Public FILE API](stream.h) · [Xiph Ogg FLAC mapping](https://xiph.org/flac/ogg_mapping.html) · [RFC 9639](https://www.rfc-editor.org/rfc/rfc9639.html)

**Reading.** The checked reader requests the fixed header, lacing table and exact remaining body in turn. It verifies the entire page before publishing packets. Only the last completed packet receives the page granule. A later partial packet can extend into another page. The C adapter retains one physical page, the selected partial packet and reusable PCM storage. It never seeks. A very large packet can span any number of pages and requires storage for its actual bytes. The caller supplies independent input and output FILEs and retains ownership of them. An observer borrows its encoded frame only during the callback. [Checked pages](page.vive) · [FLAC mapping and time](flac.vive) · [File adapter](stream.c) · [RFC 3533](https://www.rfc-editor.org/rfc/rfc3533.txt)

**Writing.** Supply the first serial number and the input native FLAC streams. The writer publishes all identification pages first. It then emits Vorbis comments and interleaves pages by the rounded sample time of their last complete packet. Each stream retains one encoded input frame and bounded page storage. The default target is one second. `ogg_flac_mux_duration` also accepts zero to disable the time threshold or a shorter interval for lower latency. A full 255-lace table forces a page boundary, even if the packet still needs its final zero-length lace. User comments are preserved in source order, and the bitexact Vorbis vendor is `ffmpeg`. Native FLAC speaker-mask comments that supply the stream layout are omitted from the Ogg comments. Native padding, seek tables and other optional metadata are outside this writer profile. [Page packing](batch.vive) · [Pinned stock muxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/oggenc.c)

## Reader policies

| Input | FFmpeg-compatible default | Strict logical stream |
| --- | --- | --- |
| Junk or incorrect page CRC | Resynchronizes within 65,306 skipped bytes. At 65,307 it stops and can return an already-decoded prefix. A continuation with a missing prefix is discarded until its packet ends. | Refuses at the affected page. |
| Malformed Vorbis-comment string length | Skips the optional metadata and can still decode the audio. | Checks the vendor and every declared string before accepting the metadata. |
| Missing sequence number or continuation flag | Ignores sequence gaps and can join an already buffered prefix. | Checks sequence progression modulo 2³² and verifies continuation flags. |
| Incorrect page granule | Reads the frame's own sample position. | Checks that the granule on the final completed FLAC frame equals its sample endpoint. |
| Valid Ogg CRC around a damaged FLAC CRC16 footer | Exposes the original packet. PCM decoding ignores the bad footer, as stock does. Only the decoder's private buffer is normalized. | Rejects the bad FLAC footer. |
| Sequential one-stream groups with different serials and matching PCM layout | Follows the replacement stream, continues timestamps and omits repeated native metadata. Stream-copy retains the initial STREAMINFO, as stock does on a pipe. | Selects each logical stream separately and restarts its sample clock. |
| An identification/comment pair without any audio | The stock-compatible mux emits these two pages. The demuxer refuses a stream with no audio packet. | Accepts an empty stream with an explicit EOS and refuses a missing EOS. |

A valid prefix can already have reached an output pipe when a later page fails. A replacement that changes channel count, sample rate or sample width requires output renegotiation. The API currently refuses it. Parallel logical streams can have different audio parameters. The FLAC reader skips Opus and other unselected codecs. [Pinned stock demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/oggdec.c) · [Pinned FLAC mapping](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/oggparseflac.c)

## Replay

```sh
python3 ports/ffmpeg/ogg/check.py --native-c core/.lake/build/bin/nativeC \
    --stock /path/to/pinned/ffmpeg --out /tmp/vive-ogg-release
python3 ports/ffmpeg/ogg/check.py --native-c core/.lake/build/bin/nativeC \
    --stock /path/to/pinned/ffmpeg --out /tmp/vive-ogg-asan --sanitize
/tmp/vive-ogg-release/ogg-flac mux input.flac output.ogg 411 default
/tmp/vive-ogg-release/ogg-flac decode output.ogg - 0 strict > output.pcm
```

Use FFmpeg and ffprobe 8.1.1 with FLAC, Ogg and the native Opus encoder enabled. The checker generates independent PCM, compares stock packet timestamps, durations and sizes over files and real OS pipes, and compares complete muxed bytes. It includes a split eight-channel frame, two rates in the same physical stream, sequential links, a mixed Opus/FLAC file, damaged pages and native frames, and publication before input EOF. Direct FFI guards cover maximal lacing, zero terminators, checksum refusal and undersized output. The sanitizer run instruments the checked code and the complete FILE adapter. [Build exports](modules.py) · [Component runner](check.py) · [Component release observations](results.json) · [Component sanitizer observations](sanitized.json)

## Public command

```sh
vive-ffmpeg -f ogg -i pipe:0 -map 0:a:1 -f s16le pipe:1
vive-ffmpeg -i mixed.ogg -map 0:2 -c:a copy -f flac selected.flac
vive-ffmpeg -i left.flac -i right.flac -map 0:a:0 -map 1:a:0 -c:a copy \
    -bitexact -serial_offset 411 -page_duration 1000000 output.ogg
```

`0:a:N` counts registered audio streams, including Opus and Vorbis. `0:N` counts physical streams, including Skeleton data. With one input and no map, the command selects the audio stream with the most declared channels, preferring the earlier stream on a tie. Choosing an unsupported codec or a nonexistent index fails before creating or truncating the destination. The decoder handles FLAC. The supported raw outputs are U8, S16LE, S24LE, S24BE, S32LE, A-law and µ-law. Stream copy to `-f data` writes the encoded audio packets. Copy to `-f flac` writes a decodable native stream with its original frames. [Checked stream selection](selection.vive) · [Shared Opus grammar](../opus/packet.vive)

Native FLAC inputs can stream into one multiplexed Ogg output. Multiple input files require explicit maps. Ogg-to-Ogg copy stages each selected native FLAC stream in a temporary file before writing the output. The current mux accepts one selection per input. `-bitexact` uses consecutive serial numbers starting at `-serial_offset`; the normal mux obtains an independent random serial per stream and writes the pinned FFmpeg 8.1.1 vendor and encoder fields. Native FLAC `encoder` tags are replaced, leaving the other admitted user comments in order. The adapter checks the actual output descriptor against every input before truncation, including hard links. [Command adapter](command.c)

The public runner compared 42 mapped or automatic choices over real files and pipes. A stock-generated Opus/FLAC group with a Skeleton header distinguishes audio index 1 from physical index 2. Registered packet traces check FFprobe PTS, duration and size against each physical page's last-completion granule. Two-input bitexact outputs matched stock byte for byte. Normal outputs matched after replacing random serials and their dependent CRCs. The complete audio command and observer were also built with ASan and UBSan. Both runs used the ordinary Core compiler from `fc5d5d5307b5efda65744ae73528238c06740a34` and FFmpeg 8.1.1 from `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Public runner](cli_check.py) · [Public CLI observations](cli-results.json) · [Whole-CLI sanitizer observations](cli-sanitized.json)

```sh
python3 ports/ffmpeg/build.py --audio-only --out /tmp/vive-ogg-cli
python3 ports/ffmpeg/ogg/cli_check.py --app /tmp/vive-ogg-cli/vive-ffmpeg \
    --tool /tmp/vive-ogg-release/ogg-flac --stock /path/to/pinned/ffmpeg
```
