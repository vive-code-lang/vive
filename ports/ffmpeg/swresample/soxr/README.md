# Optional libsoxr engine

FFmpeg's `--enable-libsoxr` selects an external sample-rate converter. When
`--enable-libvive-swr` is also enabled, [engine.vive](engine.vive) supplies
FFmpeg's callbacks for engine creation, sample-format and filter selection,
conversion, flushing and delay. The [adapter](adapter.h) passes channel planes
to libsoxr, which computes the filtered audio. A normal swresample build
continues to work without libsoxr.

FFmpeg can accept more input than fits the caller's output buffer. At EOF,
the Surface callback first submits the remaining input without requesting
output. It then signals end of stream. Pinned FFmpeg 8.1.1 can signal EOF
before delivering its pending input, which can crash libsoxr 0.1.3 on the
next call. The public API check resamples identical stereo data from 22,050
to 48,000 Hz with two output buffer sizes. It compares all samples from the
constrained Surface run with a stock run that can accept the output.

The output-size bound and delay include both the input queued by FFmpeg and
the samples held inside libsoxr. With 4,096 mono samples at 48,000 Hz and
zero output capacity, the pinned adapter reports a one-sample bound even
though the stream produces 3,763 samples at 44,100 Hz. The check verifies the
bound, delay and all 3,763 samples against a stock run with sufficient space.

Run the comparison from the repository root with an FFmpeg 8.1.1 stock build
configured using `--enable-libsoxr`. Its `libswresample/libswresample.a` and
`libavutil/libavutil.a` must be built, and `pkg-config soxr` must resolve the
same installed library.

```sh
python3 ports/ffmpeg/swresample/soxr/check.py --stock /path/to/ffmpeg-build
```

The check compares clocks, result counts and PCM for float, double and
32-bit integer conversions. Libsoxr seeds its 16-bit dither separately for
each engine from its address and wall time, so the S16 check compares each
sample within the two-integer-unit difference possible between independent
dither draws.
