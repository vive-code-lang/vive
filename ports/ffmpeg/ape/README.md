# Monkey’s Audio

FFmpeg 8.1.1 registers three Surface implementations for Monkey’s Audio. The raw [demuxer](format/header.vive) reads the descriptor, indexes frames, seeks and constructs decoder packets. The [audio decoder](decoder/frames.vive) owns packet admission, adaptive filters, predictors, CRCs, output and flush. The shared [APEv2 reader](tags/read.vive) and [writer](tags/write.vive) also serve other containers.

The native adapters lend AVPacket and AVFrame buffers, allocate codec scratch, publish stream parameters and call AVIO. The decoder supports the upstream mono and stereo 8-, 16- and 24-bit formats and its version-dependent compression levels. Older frames use a padded MSB-first reader. Later ones maintain a range interval and separate Rice state for each channel. A decoder can deliver one compressed frame across several AVFrame callbacks.

## Compare the registered implementations

The combined builder discovers the `ape-decode`, `ape-format` and `ape-tags` providers. Supply matching stock and Surface builds and the official [FFmpeg FATE sample tree](https://samples.ffmpeg.org/fate-suite/) to the comparison scripts.

```sh
python3 ports/ffmpeg/ape/decoder/check.py --stock "$STOCK" --checked "$CHECKED" \
  --samples "$SAMPLES" --out "$SCRATCH/fate"
python3 ports/ffmpeg/ape/decoder/api_check.py --stock "$STOCK" \
  --samples "$SAMPLES" --out "$SCRATCH/api"
python3 ports/ffmpeg/ape/decoder/vendor_check.py --stock "$STOCK" --checked "$CHECKED" \
  --mac "$MAC" --out "$SCRATCH/vendor"
```

The first command runs the upstream Monkey’s Audio and cover-art FATE references, then compares packet delivery on the original recordings. The API probe exercises direct and public calls, retains frame and packet buffers across close, and injects allocation failures at their actual call sites. The vendor check creates 105 complete files with the [Monkey’s Audio 13.43 SDK](https://monkeysaudio.com/files/MAC_1343_SDK.zip), verifies the source PCM with the SDK, and compares both FFmpeg builds against it. An existing vendor corpus can be reverified with `--reuse`.

### Two differences from native FFmpeg 8.1.1

- The stereo predictor keeps its position in the 512-sample history across delivery callbacks. Stock FFmpeg resets that position at each callback. At `-max_samples 997` the difference can start at the first sample of the second AVFrame. The FATE comparison records unmodified stock separately from the [single-change stock cursor control](decoder/cursor_oracle.py).
- The adaptive filter adds its rounding bias in a 32-bit accumulator, as the SDK does. Widening first alters PCM on two 16-bit level-5000 music cases in the independent corpus. [Adaptive filter](decoder/filter.vive)

On the M5 qualification, Surface recovered the original PCM on all 105 complete streams at both 4,608 and 997 samples per delivery with CRC errors set to fail. Stock recovered 103 and 64 respectively. All 15 upstream FATE references passed on both.

The decoder and demuxer adapt the retained Vive implementation at [a8a2e0dd](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf11e9aec66296d569c1103a82d1f4/ports/ffmpeg/ape) to logical Surface. FFmpeg’s original notices and license terms apply to the adapted code.
