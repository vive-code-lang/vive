# Ogg FLAC and Opus

The standalone command reads, writes and multiplexes version-1 Ogg FLAC on files or pipes. It can return the native FLAC stream, decoded interleaved PCM, or individual encoded frames with their serial, sample timestamp, duration and page granule.

A caller can select a FLAC stream even if an Opus stream occupies the first physical track. The checked FLAC decoder produces left-aligned S16LE up to 16 bits and left-aligned S32LE for wider samples. [Public FILE API](stream.h) · [Xiph Ogg FLAC mapping](https://xiph.org/flac/ogg_mapping.html) · [RFC 9639](https://www.rfc-editor.org/rfc/rfc9639.html)

For a patched FFmpeg executable, start with its [page reader and
seeking](demux/README.md), [shared lacing](lacing.md), [FLAC
mappings](flac_mapping/README.md), [Opus timestamps](#registered-ogg-opus-demuxer),
[other codec mappings](codecs/README.md) or [registered muxers](mux/README.md).

## Public command

Try a lossless round trip with two signed 16-bit samples. From the repository
root, with [Core](../../../core/README.md#try-it) and Clang installed, build
the standalone audio command. Encode native FLAC, copy the encoded frames
into Ogg and decode them to the original sample format.

```sh
./dev build nativeC
WORK=$(mktemp -d)
python3 ports/ffmpeg/build.py --audio-only --out "$WORK/app"
app="$WORK/app/vive-ffmpeg"
printf '\001\000\377\377' > "$WORK/in.s16le"
"$app" -f s16le -ar 48000 -ac 1 -i "$WORK/in.s16le" -f flac "$WORK/sample.flac"
"$app" -i "$WORK/sample.flac" -c:a copy -f ogg "$WORK/sample.ogg"
"$app" -f ogg -i "$WORK/sample.ogg" -f s16le "$WORK/out.s16le"
cmp "$WORK/in.s16le" "$WORK/out.s16le"
```

`cmp` exits 0 when all four PCM bytes match. With your own multistream files,
use a map to select an audio track or combine two native FLAC streams.

```sh
"$app" -f ogg -i pipe:0 -map 0:a:1 -f s16le pipe:1
"$app" -i mixed.ogg -map 0:2 -c:a copy -f flac selected.flac
"$app" -i left.flac -i right.flac -map 0:a:0 -map 1:a:0 -c:a copy \
    -bitexact -serial_offset 411 -page_duration 1000000 output.ogg
```

`0:a:N` counts registered audio streams, including Opus and Vorbis. `0:N` counts physical streams, including Skeleton data. With one input and no map, the command selects the audio stream with the most declared channels, preferring the earlier stream on a tie. Choosing an unsupported codec or a nonexistent index fails before creating or truncating the destination. The decoder handles FLAC. The supported raw outputs are U8, S16LE, S24LE, S24BE, S32LE, A-law and µ-law. Stream copy to `-f data` writes the encoded audio packets. Copy to `-f flac` writes a decodable native stream with its original frames. [Checked stream selection](selection.vive) · [Shared Opus grammar](../opus/packet.vive)

Native FLAC inputs can stream into one multiplexed Ogg output. Multiple input files require explicit maps. Ogg-to-Ogg copy stages each selected native FLAC stream in a temporary file before writing the output. The current mux accepts one selection per input. `-bitexact` uses consecutive serial numbers starting at `-serial_offset`; the normal mux obtains an independent random serial per stream and writes the pinned FFmpeg 8.1.1 vendor and encoder fields. Native FLAC `encoder` tags are replaced, leaving the other admitted user comments in order. The adapter checks the actual output descriptor against every input before truncation, including hard links. [Command adapter](command.c)

## Standalone FILE API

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

Use the stock FFmpeg directory `STOCK` from the [build guide](../libraries.md#choose-the-build).
The first check builds `ogg-flac` for direct access to strict reading.
Use `WORK`, `app` and `sample.flac` from the public command example.

```sh
python3 ports/ffmpeg/ogg/check.py --native-c core/.lake/build/bin/nativeC \
    --stock "$STOCK/ffmpeg" --out "$WORK/release"
python3 ports/ffmpeg/ogg/check.py --native-c core/.lake/build/bin/nativeC \
    --stock "$STOCK/ffmpeg" --out "$WORK/sanitized" --sanitize
"$WORK/release/ogg-flac" mux "$WORK/sample.flac" "$WORK/strict.ogg" 411 default
"$WORK/release/ogg-flac" decode "$WORK/strict.ogg" - 0 strict > "$WORK/strict.pcm"
```

Use FFmpeg and ffprobe 8.1.1 with FLAC, Ogg and the native Opus encoder enabled. The checker generates independent PCM, compares stock packet timestamps, durations and sizes over files and real OS pipes, and compares complete muxed bytes. It includes a split eight-channel frame, two rates in the same physical stream, sequential links, a mixed Opus/FLAC file, damaged pages and native frames, and publication before input EOF. Direct FFI guards cover maximal lacing, zero terminators, checksum refusal and undersized output. The sanitizer run instruments the checked code and the complete FILE adapter. [Build exports](modules.py) · [Component runner](check.py) · [Component release observations](results.json) · [Component sanitizer observations](sanitized.json)

The public runner compared 42 mapped or automatic choices over real files and pipes. A stock-generated Opus/FLAC group with a Skeleton header distinguishes audio index 1 from physical index 2. Registered packet traces check FFprobe PTS, duration and size against each physical page's last-completion granule. Two-input bitexact outputs matched stock byte for byte. Normal outputs matched after replacing random serials and their dependent CRCs. The complete audio command and observer were also built with ASan and UBSan. Both runs used the ordinary Core compiler from `fc5d5d5307b5efda65744ae73528238c06740a34` and FFmpeg 8.1.1 from `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Public runner](cli_check.py) · [Public CLI observations](cli-results.json) · [Whole-CLI sanitizer observations](cli-sanitized.json)

```sh
python3 ports/ffmpeg/ogg/cli_check.py --app "$app" \
    --tool "$WORK/release/ogg-flac" --stock "$STOCK/ffmpeg"
```

## Registered Ogg Opus demuxer

The registered Ogg demuxer can also share its page and packet lacing with the standalone FLAC reader. A three-track FLAC, Vorbis and Opus file was compared on regular input and stdin. [Common lacing and track results](lacing.md)

FFmpeg 8.1.1 built with `--enable-libvive-oggopus` uses checked Vive in its existing `ff_opus_codec` header and packet callbacks. The checked callbacks allocate stream state through FFmpeg, reject channel changes and apply both initial and in-band headers and comments. It shares the Opus TOC parser, walks the remaining laces to find the first packet timestamp, applies pre-skip and shortens the last packet at the page granule. A wholly discarded final packet still has duration one. The callback borrows libavformat's assembled page bytes and laces. FFmpeg owns the stream, packet references, codec extradata, metadata dictionaries, seek machinery and waveform decoder. [Checked decisions](registered.vive) · [Native state updates](ogg_opus_adapter.h) · [Upstream integration](registered.patch)

On Linux x86-64, stock and checked FFprobe matched all packet fields and payloads for 39 inputs on both files and pipes. Twenty-seven inputs are generated by the runner. Twelve additional files were preserved from the earlier Ogg Opus investigation. The comparisons include a packet continued onto the next page, a 66,000-byte comment, two serials, a backward seek, a CRC hole and refused headers. FFmpeg stream copy matched across all 78 runs. Ten generated inputs also matched decoded PCM on both transports. The first packet in the grouped terminal fixture has PTS −120 and skips 120 samples. The last discards 599 samples. Replacing only Vive's pre-skip subtraction with addition changes the first FFprobe PTS from −120 to +120. [Linux results](registered-results.json) · [Comparison runner](registered_check.py)

Follow the [source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)
to set `ARCHIVE`. The following script builds an isolated pair for the Opus
callbacks and a modified provider to check that the callbacks are reached.

```sh
OUT=$(mktemp -d)
NATIVEC="$PWD/core/.lake/build/bin/nativeC"
RUNTIME="$PWD/core/runtime"
for mode in stock vive; do
    python3 ports/ffmpeg/ogg/registered_build.py --mode "$mode" --out "$OUT" \
        --archive "$ARCHIVE" --native-c "$NATIVEC" --runtime "$RUNTIME" --cc clang
done
python3 ports/ffmpeg/ogg/registered_check.py --stock "$OUT/stock" --checked "$OUT/vive" \
    --mutation-dir "$OUT/mutant" --native-c "$NATIVEC" --runtime "$RUNTIME" --cc clang \
    --report "$OUT/comparison.json"
```

The Linux record uses Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` and the pinned FFmpeg 8.1.1 archive. Pass `--restored DIRECTORY` to include the twelve retained files. The standalone Darwin receipt covered six matched groups, nine edge policies, two malformed cases and publication before EOF. The registered Linux results above use the actual FFmpeg binaries.

In a separate output root, `--sanitize` builds the C code and Core exports with ASan and UBSan. Both instrumented binaries matched the same 78 runs, including the three header refusals on both transports. The candidate and stock Ogg objects import both runtimes. [Instrumented Linux results](registered-sanitized.json)
