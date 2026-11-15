# Standalone native FLAC decoding

Related command profiles: [FLAC encoding](flac_output.md), [incremental FLAC input](flac_stream.md) and [WAVE input](wave/README.md#streaming-input). The optional FFmpeg registration is a [separate integration](upstream/flac.md).

The standalone audio command decodes native FLAC streams with 4–32 bits per sample and one through eight channels. It accepts the independent channel assignments and all three stereo decorrelations in RFC 9639. The side channel of a 32-bit stereo stream can occupy 33 bits, including in verbatim samples or LPC prediction. Samples leave the decoder in their original channel order. [FLAC frame and subframe specification](https://www.rfc-editor.org/rfc/rfc9639.html#section-9) · [Checked frame decoder](flac.vive) · [Subframe prediction and residuals](flac_subframe.vive)

```sh
python3 ports/ffmpeg/build.py --audio-only --out .research-cache/ffmpeg/standalone-audio
app=.research-cache/ffmpeg/standalone-audio/vive-ffmpeg
"$app" -f flac -i input.flac -f s32le output.s32le
cat input.flac | "$app" -f flac -i - -c:a pcm_s24le -f wav output.wav
```

The checked frame export returns the exact number of input bytes consumed and output bytes produced. It returns interleaved, little-endian signed PCM in 16-bit containers for source depths up to 16, or 32-bit containers for greater depths. Samples are left-aligned. For example, the 24-bit sample −1 has the S32LE bytes `00 ff ff ff`. The CLI uses the checked WAVE PCM converter for the requested output width. [Frame implementation](flac.vive) · [PCM conversion](wav_pcm.vive)

The parser checks the frame header, subframe widths, predictive range, padding and footer CRC before publishing PCM. It returns a refusal with both result words and all destination bytes untouched on truncation, a short destination, invalid sample reconstruction or allocation failure. Independent surround frames reuse one channel scratch owner and stage the interleaved samples until the last channel and footer have passed. Files and pipes now use the incremental packet reader; the raw command can emit a complete frame without waiting for the next frame or EOF. The CLI also checks the decoded sample count against a nonzero STREAMINFO total. Valid frames preceding a later error can already have reached raw output. The WAVE path waits for a complete valid input. [Incremental packet boundaries and ownership](flac_stream.md) · [Frame checks](flac_check.py) · [File and pipe checks](flac_cli_check.py)

WAVE output uses the FLAC speaker layout for the decoded channel count. A valid `WAVEFORMATEXTENSIBLE_CHANNEL_MASK` Vorbis comment supplies an alternative. The mask describes channel order and does not remix samples. The checked parser handles case-insensitive names and decimal, octal or hexadecimal masks, including FFmpeg's first-value behavior for a repeated tag. [FLAC layout reader](flac_layout.vive) · [Pinned FFmpeg layout defaults](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flac.c#L33) · [Pinned FFmpeg comment reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/flacdec.c#L197)

## Reproduce

Use a stock FFmpeg 8.1.1 build with the FLAC encoder/decoder, raw signed 16-/24-/32-bit PCM and WAVE, plus its sibling ffprobe. The acceptance script checks 319 authored frames, including every legal source precision and channel assignment, against both independent integer PCM and stock decoded bytes. Eleven stock 24-bit encodes exercise 55 actual frame boundaries, all eight channel counts, four stereo assignments and a one-sample final block. At the whole-command boundary, the legacy mono/stereo S16 WAVE pipe retains its finite RIFF header and matches stock regular-file output. The wider and surround paths match stock pipe and regular-file output separately. [Recorded release, sanitizer and Lean results](results/flac/standalone-precision.json) · [Precision and layout tests](flac_precision_check.py) · [Subframe edge cases](flac_subframe_check.py)

```sh
python3 ports/ffmpeg/flac_precision_check.py --cli "$app" --reference "$FFMPEG"
python3 ports/ffmpeg/flac_subframe_check.py --sanitize --reference "$FFMPEG"
```

Pass `--lake /path/to/lake` to the precision checker to replay selected accepted and refused frames in the Lean interpreter. Its denial policy verifies that every live sample owner is released on failure. The standalone audio build links no external codec library. The optional libavcodec substitution also decodes 4–32-bit frames with one through eight channels when it has a bounded STREAMINFO block. [Build](build.py) · [Registered stock and Vive decoder checks](results/flac/registered-precision.json) · [Upstream adapter](upstream/flac.patch) · [Standalone FLAC encoding](flac_output.md)
