# Integer PCM in RIFF/WAVE

The standalone command reads and writes unsigned 8-bit and signed little-endian 16-, 24- and 32-bit integer PCM with one to eight interleaved channels. For example, this converts packed 24-bit WAVE to left-aligned signed 32-bit samples.

```sh
vive-ffmpeg -f wav -i input.wav -f s32le samples.raw
vive-ffmpeg -f s24le -ar 48000 -ac 6 -i samples.raw -c:a pcm_s24le -f wav output.wav
```

The checked reader validates the format tag, byte rate, block alignment, extensible GUID, valid precision and speaker count. It skips padded RIFF chunks and rejects an incomplete interleaved frame. Three-byte mono samples and six-byte stereo frames use actual division to find their boundaries. The 24-byte demux result retains its original six fields. A caller providing 28 bytes also receives the source speaker mask, or zero if unspecified. [Format and file reader](../wav.vive) · [Streaming framing](../wav_stream.vive)

The checked writer follows FFmpeg 8.1.1’s `-bitexact` integer header choices. It uses WAVEFORMATEXTENSIBLE for PCM24/32, sample rates above 48 kHz, and layouts beyond ordinary mono/stereo. Default raw inputs use FFmpeg’s channel layouts. An explicit source layout can be carried into the output; FFmpeg leaves reserved speaker positions unspecified in the header. For seekable files, the RIFF size includes any odd-byte data pad, while the data size excludes it. Open PCM streams use `0xffffffff` for both sizes and emit no pad at EOF. The native adapter owns file descriptors, not the format decisions. [Header writer](../wav_mux.vive) · [Pipe handling](../wav_stream.md)

Narrowing integer samples drops the low bits. Widening preserves amplitude by left-aligning the sample in the destination. The checked converter centers unsigned 8-bit silence at 128. A short destination or partial source sample leaves both the destination and the reported byte count untouched. [Sample conversion](../wav_pcm.vive)

An extensible precision of zero uses the full container width. Smaller valid widths are accepted when rounding them to whole bytes gives the container width, including 12-in-16, 20-in-24 and 28-in-32. The pinned decoder chooses different framing for widths that round to fewer bytes. In particular, it treats 24 valid bits in a 32-bit word as Cool Edit floating point. This integer path refuses that form, the float16 marker used by Cool Edit, IEEE float subtypes and integer containers other than 8, 16, 24 or 32 bits. RF64/BW64 and big-endian RIFX have a separate, 64-bit reader and checked writers. [Wide containers and FFmpeg behavior](wide.md)

## Replay

Build the standalone command with the desired Core `nativeC`. The comparison uses unmodified FFmpeg 8.1.1 with PCM U8, S16LE, S24LE and S32LE codecs and raw muxers/demuxers enabled. The checker emits and compiles the checked entries in a temporary directory and runs its native guard fixture under AddressSanitizer and UndefinedBehaviorSanitizer. Supply `--cli` to exercise actual file and pipe conversions. With `--sanitized-cli`, the checker verifies ASan and UBSan symbols and repeats the CLI cases on that binary. The following is the portable invocation.

```sh
python3 ports/ffmpeg/wave/check.py --native-c core/.lake/build/bin/nativeC \
    --reference /path/to/FFmpeg-8.1.1/ffmpeg --cli /path/to/vive-ffmpeg
```

The frozen Core compiler was built at `fc5d5d5307b5efda65744ae73528238c06740a34`. The test compares 86 complete file/pipe outputs and 160 raw sample conversions against the pinned binary. Eighteen CLI cases cover file and pipe inputs, and named and pipe outputs, across three widths and channel counts 1, 2 and 6. Both the release and fully instrumented commands passed the same cases. A raw producer received an open WAVE header before sending its first sample. A live six-channel packed stream publishes its first 18-byte frame before EOF, then rejects a one-byte tail after its two complete frames. A nondefault three-channel speaker mask also survives a WAVE-to-WAVE conversion through a pipe. [Replay](check.py) · [Output canaries](guards.c) · [Results](results.json)

For a fresh local comparison, direct any new report to scratch with `--report /tmp/wave.json`. The reference argument is the FFmpeg executable, while `--cli` selects the standalone Vive command.
