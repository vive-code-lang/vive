# AAC encoder psychoacoustics

The registered AAC encoder uses this Surface provider to choose transform windows, estimate audible noise and allocate bits across frequency bands. Enable it with `--enable-libvive-aac-encoder-psy` when building pinned FFmpeg 8.1.1.

[Initialization](init.vive) computes Bark spacing, absolute hearing thresholds, spreading coefficients and the initial reservoir and channel state. The [window selector](window.vive) detects attacks in high-pass-filtered PCM lookahead and groups short blocks. [Analysis](analysis.vive) spreads maskers across adjacent bands, limits pre-echo using the previous frame, and adjusts thresholds and hole avoidance against the available bit budget. Its [spectral and reservoir calculations](thresholds.vive) operate on checked coefficient and band-size views.

The FFmpeg adapter retains the `FFPsyModel` callback and structure layouts. The checked procedures implement the floating-point decisions. FFmpeg supplies model allocations, channel groups and the surrounding codec.

Build and compare stock and checked tools, then exercise the model directly from the repository root.

```sh
for variant in stock vive; do
    python3 ports/ffmpeg/aac/encoder/psy/build.py "$variant" \
        --out "$WORK" --archive "$FFMPEG_811_TAR"
done
python3 ports/ffmpeg/aac/encoder/check.py --stock "$WORK/stock" --vive "$WORK/vive" --report "$WORK/public.json"
for check in init window analysis; do
    python3 "ports/ffmpeg/aac/encoder/psy/tests/$check.py" \
        "$WORK/stock" "$WORK/link" --sanitizers
done
```

The initialization comparison includes both allocation failures and invalid cutoffs. The window comparison checks attack detection, grouping and all four window sequences with and without lookahead. The analysis comparison drives mono and stereo histories through changing spectra, rates, quality settings and sequential windows. It compares public output and retained per-band, coefficient and reservoir state.
