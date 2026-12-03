# Integer PCM in RIFF/WAVE

Use this guide for integer PCM in the standalone `vive-ffmpeg` command.
It reads and writes interleaved audio with one to eight channels, using
unsigned 8-bit or signed little-endian 16-, 24- or 32-bit samples.

- For RF64, BW64 or big-endian RIFX, see [wide containers and strict reading](wide.md).
- For tags on filtered μ-law audio, see [RIFF INFO ownership](info-ownership.md).
- For a patched FFmpeg build, see the [registered WAV reader and writer](../wav/README.md),
  [Wave64](../w64/README.md) and [shared WAVEFORMAT descriptors](../waveformat/README.md).

## Convert packed samples

With the [Core toolchain](../../../core/README.md#try-it) and Clang available,
run the following from the repository root. The raw input contains the three
signed 24-bit samples −1, 0 and 1. We wrap them in mono WAVE and read them
back as 32-bit samples.

```sh
./dev build nativeC
WORK=$(mktemp -d)
python3 ports/ffmpeg/build.py --audio-only --out "$WORK/app"
app="$WORK/app/vive-ffmpeg"
printf '\377\377\377\000\000\000\001\000\000' > "$WORK/in.s24le"
"$app" -f s24le -ar 48000 -ac 1 -i "$WORK/in.s24le" -c:a pcm_s24le -f wav "$WORK/convert.wav"
"$app" -f wav -i "$WORK/convert.wav" -f s32le "$WORK/out.s32le"
python3 -c 'import struct,sys; print(struct.unpack("<3i",open(sys.argv[1],"rb").read()))' "$WORK/out.s32le"
```

The last line prints `(-256, 0, 256)`. Widening shifts the sample left
eight bits to preserve its amplitude relative to full scale. Narrowing
drops low bits. Unsigned 8-bit silence is 128. A short destination or
partial source sample leaves both the destination and the reported byte count
untouched. [Sample conversion](../wav_pcm.vive)

## File layout and precision

The checked reader validates the format tag, byte rate, block alignment, extensible GUID, valid precision and speaker count. It skips padded RIFF chunks and rejects an incomplete interleaved frame. Three-byte mono samples and six-byte stereo frames use actual division to find their boundaries. The 24-byte demux result retains its original six fields. A caller providing 28 bytes also receives the source speaker mask, or zero if unspecified. [Format and file reader](../wav.vive) · [Streaming framing](../wav_stream.vive)

The checked writer follows FFmpeg 8.1.1’s `-bitexact` integer header choices. It uses WAVEFORMATEXTENSIBLE for PCM24/32, sample rates above 48 kHz, and layouts beyond ordinary mono/stereo. Default raw inputs use FFmpeg’s channel layouts. An explicit source layout can be carried into the output; FFmpeg leaves reserved speaker positions unspecified in the header. For seekable files, the RIFF size includes any odd-byte data pad, while the data size excludes it. Open PCM streams use `0xffffffff` for both sizes and emit no pad at EOF. The native adapter owns the file descriptors. [Header writer](../wav_mux.vive) · [Pipe handling](#streaming-input)

An extensible precision of zero uses the full container width. Smaller valid widths are accepted when rounding them to whole bytes gives the container width, including 12-in-16, 20-in-24 and 28-in-32. The pinned decoder chooses different framing for widths that round to fewer bytes. In particular, it treats 24 valid bits in a 32-bit word as Cool Edit floating point. This integer path refuses that form, the float16 marker used by Cool Edit, IEEE float subtypes and integer containers other than 8, 16, 24 or 32 bits. RF64/BW64 and big-endian RIFX have a separate, 64-bit reader and checked writers. [Wide containers and FFmpeg behavior](wide.md)

## Replay

Build the standalone command with the desired Core `nativeC`. The comparison uses unmodified FFmpeg 8.1.1 with PCM U8, S16LE, S24LE and S32LE codecs and raw muxers/demuxers enabled. The checker emits and compiles the checked entries in a temporary directory and runs its native guard fixture under AddressSanitizer and UndefinedBehaviorSanitizer. Supply `--cli` to exercise actual file and pipe conversions. With `--sanitized-cli`, the checker verifies ASan and UBSan symbols and repeats the CLI cases on that binary. Use `STOCK` from the [build guide](../libraries.md#choose-the-build) and `app` from the conversion above.

```sh
python3 ports/ffmpeg/wave/check.py --native-c core/.lake/build/bin/nativeC \
    --reference "$STOCK/ffmpeg" --cli "$app" --report "$WORK/wave.json"
```

The frozen Core compiler was built at `fc5d5d5307b5efda65744ae73528238c06740a34`. The test compares 86 complete file/pipe outputs and 160 raw sample conversions against the pinned binary. Eighteen CLI cases cover file and pipe inputs, and named and pipe outputs, across three widths and channel counts 1, 2 and 6. Both the release and fully instrumented commands passed the same cases. A raw producer received an open WAVE header before sending its first sample. A live six-channel packed stream publishes its first 18-byte frame before EOF, then rejects a one-byte tail after its two complete frames. A nondefault three-channel speaker mask also survives a WAVE-to-WAVE conversion through a pipe. [Replay](check.py) · [Output canaries](guards.c) · [Results](results.json)

## Streaming input

The reverse FLAC-to-WAVE command and its output layout are documented under [FLAC decoding](../flac_decode.md).

The standalone command can read unsigned 8-bit or signed little-endian 16-, 24- and 32-bit PCM WAVE with one to eight channels. It can emit raw PCM while the producer is still running. The FLAC writer accepts integer PCM in the source widths and channel layouts described in its [output profile](../flac_output.md).

```sh
"$STOCK/ffmpeg" -v error -i "$WORK/convert.wav" -c:a pcm_s24le -f wav pipe:1 |
  "$app" -f wav -i - -f flac "$WORK/output.flac"
```

For integer PCM output, use `-f u8 -`, `-f s16le -`, `-f s24le -`, or `-f s32le -`. The raw A-law and μ-law outputs use `-f alaw -` and `-f mulaw -`. FFmpeg 8.1.1 gives a nonseekable WAVE both a RIFF size and a data size of `0xffffffff`. In that case, the data ends at physical EOF. A finite data chunk contributes only its declared payload. The parser consumes odd-byte padding and ancillary chunks separately. A finite RIFF ends exactly at its declared boundary, even when another reader shares the pipe. Capture a streamed WAVE to disk and the same unknown-size decoding works from that file.

PCM and G.711 output publish each complete interleaved frame, retaining at most one incomplete frame across reads (up to 31 bytes for eight channels of 32-bit PCM). FLAC writes its header and publishes complete 4,096-sample blocks; the final aligned short block is encoded at EOF or a declared data end. Seekable FLAC output records the final sample count and decoded PCM MD5. If a pipe ends early or trailing metadata is malformed, the command returns an error. A receiver can already have complete raw samples or FLAC frames. One incomplete stereo frame never contributes half a sample pair.

Ordinary finite WAVE files on disk still validate the whole container before any audio is emitted. A finite pipe may put data before format. Only that out-of-order payload is saved and replayed after its format arrives. Finite G.711 and IMA inputs retain their existing decoders. EOF-sized data accepts the four integer PCM widths. Finite RIFF data and open-ended PCM pipes have separate padding rules. The integer PCM tests cover these rules, extensible precision and explicit speaker masks. [RF64/BW64 and RIFX](../wave/wide.md)

The checked procedures select RIFF chunks, enforce container and sample boundaries, and distinguish a normal EOF from a truncated header or frame. The stream reuses the complete-file parser for plain PCM and WAVEFORMATEXTENSIBLE. The host owns descriptor reads, EOF, flushing, and the temporary file for out-of-order data. [Checked WAVE steps](../wav_stream.vive) · [Host adapter](../wav_stream.c)

### Streaming verification

Four real FFmpeg 8.1.1 producers were held open while the standalone command emitted enough output to recover its first 4,096 stereo frames. That meant 16,384 PCM bytes, 8,192 bytes for either G.711 law, or a 14,776-byte FLAC prefix. Both FFmpeg and reference libFLAC 1.5.0 independently decoded that prefix to the original samples. Raw milliseconds in the result measure when the test observed this output, including process startup and pipe scheduling.

The matrix also covers seekable files and pipes, mono/stereo, odd metadata, arbitrary read fragments, an empty real FFmpeg pipe, and exact stream boundaries. A second reader recovered all 26 bytes placed after a finite RIFF on the same descriptor. One separate stock observation matters for reproduction: stock FFmpeg's default mode decodes all 4,137 frames of its own short sentinel stream, while `-xerror` rejects its last short demux packet. The old standalone binary rejected a 94-byte stream from the same muxer before emitting any PCM. [Observed results](../results/wav-stream/arm64.json) · [Replay](../wav_stream_check.py)

The macOS arm64 builds used the workspace's existing `core/.lake/build/bin/nativeC` and Apple Clang 21.0.0. A separate build instrumented the audio command with AddressSanitizer and UndefinedBehaviorSanitizer and passed the same stream cases. The unchanged audio differential passed 76 comparisons and 26 refusals, including WAVE I/O. The IMA and standalone FLAC suites also passed. [Sanitizer results](../results/wav-stream/arm64-asan.json) · [IMA checks](../adpcm_wav_checks.py) · [FLAC checks](../flac_output_check.py)

Linux rebuilt the compiler and application from `d1b4144` and the two reference programs from their pinned sources. All four producers delivered 4,096 stereo frames before EOF, and the second reader recovered all 26 bytes beyond the finite RIFF. Clang 18 release and GCC 13 ASan/UBSan exercised the same cases as the Mac. A separate Mac replay used `98590c7` application source and the archived `a1b0682` compiler with unchanged compiler sources. [Linux build and results](../results/wav-stream/linux-x86_64.json) · [Mac replay](../results/wav-stream/archived-macos-sanitized.json)

Set `LIBFLAC` to the reference libFLAC 1.5.0 `flac` executable and reuse
the stock FFmpeg and standalone builds above. Add `--sanitize` to rebuild the
audio CLI under ASan and UBSan.

```sh
python3 ports/ffmpeg/wav_stream_check.py --cli "$app" --reference "$STOCK/ffmpeg" \
    --libflac "$LIBFLAC" --report "$WORK/stream.json"
```
