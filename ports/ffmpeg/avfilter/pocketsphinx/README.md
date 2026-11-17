# PocketSphinx speech recognition

The `asr` filter passes mono S16 audio to PocketSphinx at its configured sample rate. The Surface procedure builds the decoder configuration, negotiates the audio format, and tracks when speech starts and ends. After speech ends, the filter places the decoder’s hypothesis in `lavfi.asr.text` on that frame and starts the next utterance. Frames pass through with their original PCM. An utterance that is still open at EOF produces no extra frame or transcript.

The adapter calls FFmpeg’s filter, dictionary and allocation APIs and PocketSphinx’s decoder API. FFmpeg 8.1.1 uses the PocketSphinx 5prealpha interface with `pocketsphinx/pocketsphinx.h` and SphinxBase. Both `--enable-pocketsphinx` and `--enable-libvive-pocketsphinx-asr` select the registered Surface implementation. The combined build can omit the SDK.

To compare pinned stock and checked builds, point `PKG_CONFIG_PATH` at the installed SDK and `$POCKETSPHINX_SOURCE` at its source release with `test/data/goforward.raw` and `model/en-us`. The source distribution includes both the reference recording and the English model. [PocketSphinx source](https://deb.debian.org/debian/pool/main/p/pocketsphinx/pocketsphinx_0.8+5prealpha+1.orig.tar.gz) · [SphinxBase source](https://deb.debian.org/debian/pool/main/s/sphinxbase/sphinxbase_0.8+5prealpha+1.orig.tar.gz)

```sh
export PYTHONPATH=ports/ffmpeg
export PKG_CONFIG_PATH="$POCKETSPHINX_PREFIX/lib/pkgconfig${PKG_CONFIG_PATH:+:$PKG_CONFIG_PATH}"
for mode in stock vive; do
    python3 ports/ffmpeg/avfilter/pocketsphinx/build.py "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 ports/ffmpeg/avfilter/pocketsphinx/check.py "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg" "$POCKETSPHINX_SOURCE"
```

Add `--default-model` if the SDK has installed its default English model. The check uses the known phrase “go forward ten meters,” two consecutive utterances, a named language model, silence and interrupted speech. It compares PCM, transcript text, frame number and PTS. Missing models and incompatible input formats exercise FFmpeg’s public failure paths.
