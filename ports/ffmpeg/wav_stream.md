# Streaming WAVE input

The reverse FLAC-to-WAVE command and its output layout are documented under [FLAC decoding](flac_decode.md).

The standalone command can read unsigned 8-bit or signed little-endian 16-, 24- and 32-bit PCM WAVE with one to eight channels. It can emit raw PCM while the producer is still running. The FLAC writer accepts integer PCM in the source widths and channel layouts described in its [output profile](flac_output.md).

```sh
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/vive
ffmpeg -v error -f s16le -ar 48000 -ac 2 -i stereo.s16le -c:a pcm_s16le -f wav pipe:1 |
  .research-cache/ffmpeg/vive/vive-ffmpeg -f wav -i - -f flac output.flac
```

For integer PCM output, use `-f u8 -`, `-f s16le -`, `-f s24le -`, or `-f s32le -`. The raw A-law and μ-law outputs use `-f alaw -` and `-f mulaw -`. FFmpeg 8.1.1 gives a nonseekable WAVE both a RIFF size and a data size of `0xffffffff`. In that case, the data ends at physical EOF. A finite data chunk contributes only its declared payload. The parser consumes odd-byte padding and ancillary chunks separately. A finite RIFF ends exactly at its declared boundary, even when another reader shares the pipe. Capture a streamed WAVE to disk and the same unknown-size decoding works from that file.

PCM and G.711 output publish each complete interleaved frame, retaining at most one incomplete frame across reads (up to 31 bytes for eight channels of 32-bit PCM). FLAC writes its header and publishes complete 4,096-sample blocks; the final aligned short block is encoded at EOF or a declared data end. Seekable FLAC output records the final sample count and decoded PCM MD5. If a pipe ends early or trailing metadata is malformed, the command returns an error. A receiver can already have complete raw samples or FLAC frames. One incomplete stereo frame never contributes half a sample pair.

Ordinary finite WAVE files on disk still validate the whole container before any audio is emitted. A finite pipe may put data before format. Only that out-of-order payload is saved and replayed after its format arrives. Finite G.711 and IMA inputs retain their existing decoders. EOF-sized data accepts the four integer PCM widths. Finite RIFF data and open-ended PCM pipes have separate padding rules. The integer PCM tests cover these rules, extensible precision and explicit speaker masks. [WAVE integer PCM](wave/README.md) · [RF64/BW64 and RIFX](wave/wide.md)

The checked procedures select RIFF chunks, enforce container and sample boundaries, and distinguish a normal EOF from a truncated header or frame. The stream reuses the complete-file parser for plain PCM and WAVEFORMATEXTENSIBLE. The host owns descriptor reads, EOF, flushing, and the temporary file for out-of-order data. Core currently has byte views and linear foreign resources, but its standard library lacks a common read operation returning a bounded initialized prefix, EOF, or failure together with the retained reader. A reusable take-limited reader could enforce a chunk boundary for several demuxers without duplicating the host-side read limit. [Checked WAVE steps](wav_stream.vive) · [Host adapter](wav_stream.c)

## Verification

Four real FFmpeg 8.1.1 producers were held open while the standalone command emitted enough output to recover its first 4,096 stereo frames. That meant 16,384 PCM bytes, 8,192 bytes for either G.711 law, or a 14,776-byte FLAC prefix. Both FFmpeg and reference libFLAC 1.5.0 independently decoded that prefix to the original samples. Raw milliseconds in the result measure when the test observed this output, including process startup and pipe scheduling.

The matrix also covers seekable files and pipes, mono/stereo, odd metadata, arbitrary read fragments, an empty real FFmpeg pipe, and exact stream boundaries. A second reader recovered all 26 bytes placed after a finite RIFF on the same descriptor. One separate stock observation matters for reproduction: stock FFmpeg's default mode decodes all 4,137 frames of its own short sentinel stream, while `-xerror` rejects its last short demux packet. The old standalone binary rejected a 94-byte stream from the same muxer before emitting any PCM. [Observed results](results/wav-stream/arm64.json) · [Replay](wav_stream_check.py)

The macOS arm64 builds used the workspace's existing `core/.lake/build/bin/nativeC` and Apple Clang 21.0.0. A separate build instrumented the audio command with AddressSanitizer and UndefinedBehaviorSanitizer and passed the same stream cases. The unchanged audio differential passed 76 comparisons and 26 refusals, including WAVE I/O. The IMA and standalone FLAC suites also passed. [Sanitizer results](results/wav-stream/arm64-asan.json) · [IMA checks](adpcm_wav_checks.py) · [FLAC checks](flac_output_check.py)

Linux rebuilt the compiler and application from `d1b4144` and the two reference programs from their pinned sources. All four producers delivered 4,096 stereo frames before EOF, and the second reader recovered all 26 bytes beyond the finite RIFF. Clang 18 release and GCC 13 ASan/UBSan exercised the same cases as the Mac. A separate Mac replay used `98590c7` application source and the archived `a1b0682` compiler with unchanged compiler sources. [Linux build and results](results/wav-stream/linux-x86_64.json) · [Mac replay](results/wav-stream/archived-macos-sanitized.json)

```sh
python3 ports/ffmpeg/wav_stream_check.py --cli .research-cache/ffmpeg/vive/vive-ffmpeg
python3 ports/ffmpeg/wav_stream_check.py --cli .research-cache/ffmpeg/vive/vive-ffmpeg --sanitize
```
