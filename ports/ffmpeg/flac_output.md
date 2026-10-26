# Standalone FLAC output

`vive-ffmpeg` encodes packed signed 16-bit little-endian PCM and PCM16 WAVE as native mono or stereo FLAC. It links the checked frame encoder, STREAMINFO writer and MD5 implementation directly. The C adapter reads input, writes packets, and seeks back to update metadata when the destination supports it. The standalone executable uses no external codec library at runtime. [Frame encoder](flac_encode.vive) · [Checked file header](flac_output.vive) · [Incremental MD5](../../core/std/md5.vive)

```sh
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/standalone-flac
app=.research-cache/ffmpeg/standalone-flac/vive-ffmpeg
"$app" -f s16le -ar 48000 -ac 2 -i capture.s16le -f flac capture.flac
"$app" -f wav -i input.wav -c:a flac -f flac output.flac
cat capture.s16le | "$app" -f s16le -ar 48000 -ac 2 -i - -f flac - > capture.flac
```

A raw PCM pipe emits its 42-byte metadata header immediately. Each complete block of 4,096 samples per channel is encoded and flushed without waiting for another input block. EOF publishes a final short block if any whole samples remain. WAVE input uses the existing checked RIFF demuxer. A WAVE pipe is spooled so its declared container and data extent can be validated; trailing RIFF chunks never become audio.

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

Six empty, mono and stereo streams covered regular files, raw stdin, PCM16 WAVE files and stdin, redirected stdout and live pipes. FFmpeg 8.1.1 and libFLAC 1.5.0 decoded exactly the original samples. FFprobe packet positions and durations agreed with the source sample count, and libFLAC sought to the expected PCM slice inside nontrivial inputs. A reader received the metadata before writing input, then received and independently decoded a complete 11,482-byte frame while stdin was still open. It decoded all 4,137 samples after stdin closed. The same cases ran with ASan and UBSan, including incomplete samples, invalid formats and closed output. [Standalone receipts](results/flac-encode/flac_output.json) · [Xiph reference release](https://github.com/xiph/flac/releases/tag/1.5.0)
