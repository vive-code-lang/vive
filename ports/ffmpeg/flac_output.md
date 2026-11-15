# Standalone FLAC output

For the reverse command, see [FLAC decoding](flac_decode.md). [WAVE input](wave/README.md#streaming-input) describes streaming PCM input; the [upstream encoder registration](upstream/flac_encode.md) has a separate build and test scope.

`vive-ffmpeg` encodes integer PCM with one through eight channels at 8, 16, 24 or 32 bits per sample. It accepts raw `u8`, `s16le`, `s24le`, `s24be` and `s32le`, and integer PCM WAVE. The checked frame encoder, metadata writer and incremental MD5 implementation work on the same signed little-endian samples. An in-place block conversion removes the unsigned bias from U8 or reverses the bytes of S24BE before encoding. The C adapter reads input, writes packets and seeks back to finalize regular files. [Frame encoder](flac_encode.vive) · [PCM conversion and metadata](flac_output.vive) · [Incremental MD5](../../core/std/md5.vive)

```sh
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/standalone-flac
app=.research-cache/ffmpeg/standalone-flac/vive-ffmpeg
"$app" -f s16le -ar 48000 -ac 2 -i capture.s16le -f flac capture.flac
"$app" -f s24le -ar 48000 -ac 6 -i surround.s24le -f flac surround.flac
"$app" -f wav -i input.wav -c:a flac -f flac output.flac
cat capture.s16le | "$app" -f s16le -ar 48000 -ac 2 -i - -f flac - > capture.flac
```

A pipe publishes its metadata before reading the first audio block. The first 42 bytes carry the FLAC marker and STREAMINFO. When the input speaker layout differs from FFmpeg's FLAC default, a standard Vorbis comment carries the original WAVE speaker mask. Raw input and WAVE with no explicit mask use FFmpeg's ordinary default for that channel count. For example, three raw channels use FL/FR/LFE (`0xb`), while untagged three-channel FLAC implies FL/FR/FC (`0x7`). The comment keeps the PCM interleaving intact. A specified speaker outside the supported 18-bit mask is refused.

Each complete block of 4,096 samples per channel is encoded and flushed independently. EOF publishes the final short block. The WAVE reader bounds finite data chunks and can stream open-ended PCM data after its format header. Trailing RIFF chunks never become audio. [WAVE streaming](wave/README.md#streaming-input)

The standalone command also [decodes native FLAC at other source precisions and channel counts](flac_decode.md).

The fixed-block frame number is zero-based. For frame `i`, the starting sample is `i × 4096` and its timestamp is that sample divided by the rate. Regular outputs, including stdout redirected to a regular file, are finalized with the actual sample count, minimum and maximum encoded frame sizes, and the MD5 of the original interleaved PCM. STREAMINFO stores 4,096 as both declared block sizes, so the final frame can be shorter. Empty files contain no audio packets and use the MD5 of empty PCM. The 36-bit total field is zero for an empty stream. Actual sample seeking was verified against reference libFLAC on the regular files. [STREAMINFO specification](https://www.rfc-editor.org/rfc/rfc9639.html#section-8.2)

A nonseekable or append-only output advertises unknown total samples and frame-size bounds, with an all-zero MD5. Already published whole frames remain decodable if the input later ends partway through a PCM sample. The process reports failure and emits no such incomplete frame. A regular input cannot be used as its own output, including stdout opened in append mode on that input.

## Verification

Run the standalone checker against the pinned FFmpeg executable and the Xiph `flac` reference decoder.

```sh
python3 ports/ffmpeg/flac_output_check.py --cli "$app" \
    --reference .research-cache/ffmpeg/vive-flac-encode/stock/ffmpeg \
    --libflac "$(command -v flac)" --sanitize
```

The original six mono/stereo PCM16 cases covered regular files, raw and WAVE stdin, redirected stdout and live pipes. FFmpeg 8.1.1 and libFLAC 1.5.0 decoded the original samples. One reader received the metadata and independently decoded a complete 11,482-byte frame while stdin stayed open. The original cases also ran with ASan and UBSan. [PCM16 receipts](results/flac-encode/flac_output.json) · [Xiph reference release](https://github.com/xiph/flac/releases/tag/1.5.0)

The wider run covered every combination of the four precisions and eight channel counts, plus empty files at each precision and five explicit WAVE layouts. Xiph recovered the signed PCM, FFmpeg recovered the expected 32-bit samples and speaker labels from each nonempty file, and Python reproduced each regular file's MD5. FFprobe verified packet offsets, durations and frame sizes. The complete release reports matched with the workspace and frozen Core compilers on macOS arm64. The sanitized command reproduced all 41 wider cases and the six PCM16 cases. [Container and stream results](results/flac-encode/standalone-output-precision.json) · [Frame encoder results](results/flac-encode/standalone-frames-precision.json)

With three 24-bit channels, both raw S24BE and open-ended WAVE published a 99-byte metadata prefix before the first audio byte. Xiph decoded the first 36,877-byte frame while the input stayed open and recovered all 4,109 samples after EOF. Denying every checked owner allocation during empty and multiblock encodes observed zero allocation attempts in the metadata, conversion, frame and MD5 programs. [Wider replay](flac_output_wide_check.py)
