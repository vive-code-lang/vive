# Flite speech source

The checked Flite source manages shared voice registration, text option and file admission, FIFO setup and draining, output format negotiation, frame ownership, timestamps and EOF. The host adapter calls libflite for speech synthesis and uses FFmpeg’s mutex, file, FIFO, logging and frame interfaces. It preserves the five upstream voices and the original filter options.

FFmpeg selects this source when configured with both `--enable-libflite` and `--enable-libvive-flite-source`. Flite remains optional in the combined build. The standalone qualification build selects the original Flite dependency explicitly.

With Flite installed in `$FLITE_PREFIX` and the pinned FFmpeg 8.1.1 codeload archive at `$FFMPEG_ARCHIVE`, run from the repository root.

```sh
export CPATH="$FLITE_PREFIX/include" LIBRARY_PATH="$FLITE_PREFIX/lib"
export PYTHONPATH=ports/ffmpeg
for mode in stock vive; do
    python3 ports/ffmpeg/avfilter/flite_source/build.py "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 ports/ffmpeg/avfilter/flite_source/check.py "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg"
```

The comparison renders raw PCM and FRAMECRC for each voice, multiline and NUL-containing files, a zero sample limit and two sources sharing a voice. The filter API test closes one of two live contexts, injects a frame allocation failure in the survivor, drains through EOF, then opens the same voice again after its last user closed it.
