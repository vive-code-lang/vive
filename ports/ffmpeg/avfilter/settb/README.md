# FFmpeg time-base filters

The optional `--enable-libvive-settb` provider implements the two callbacks shared by FFmpeg's `settb` and `asettb` filters. The original filter names, option parser and dispatcher remain in `libavfilter/settb.c`. Vive sets the expression inputs, checks the resulting rational, rescales frame PTS, duration and EOF timestamps, and forwards frames or propagates graph status. FFmpeg evaluates the expression, converts the result to a rational, and supplies the AVFrame, queues and logging.

The provider preserves FFmpeg 8.1.1 behavior. Rescaling `AV_NOPTS_VALUE` may produce a finite negative timestamp. A returned frame retains its incoming `AVFrame.time_base` when the output link changes.

Build the matched stock and selected programs from the repository root. The archive is the FFmpeg source at revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/upstream/media_build.py --mode both --profile checked \
  --archive /path/to/n8.1.1.tar.gz --out /tmp/ffmpeg-timebase
```

For a WAV input, this command exposes the sample timestamps in FFmpeg's frame checksums. Run it with both executables on the same input.

```sh
/tmp/ffmpeg-timebase/vive/ffmpeg -v error -i recording.wav \
  -af asettb=AVTB -enc_time_base filter -frames:a 4 -f framecrc -
```

The media comparison uses the original `wav/200828-005.wav` and `h264/intra_refresh.h264` FATE samples. It compares timestamps, complete decoded bytes, file and stdin behavior, and errors for invalid time bases.

```sh
python3 ports/ffmpeg/avfilter/settb/check.py \
  /tmp/ffmpeg-timebase/stock/ffmpeg /tmp/ffmpeg-timebase/vive/ffmpeg /path/to/fate-suite
```

The Linux result includes the regular and sanitizer program identities, the actual imports in FFmpeg’s original `settb.o`, and a source change that halved the output timestamps while preserving the decoded samples and pixels. [Qualification](qualification-linux.json)
