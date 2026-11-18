# G.728 low-delay speech decoder

FFmpeg's registered decoder reads four ten-bit excitation vectors per five-byte
unit and writes twenty mono binary32 samples. A packet can contain several
units. They share an output frame and retain the predictor history.

[packet.vive](packet.vive) updates the ten-tap log-gain predictor and the
50-tap speech predictor. The preceding frame solves the first ten speech
coefficients. The next frame extends the same recursion to 50, then installs
the new synthesis filter. [model.vive](model.vive) derives the codebook
energies and synthesizes five-sample excitation vectors. RealAudio 28.8 shares
the [codebooks](../celp/ldcelp_tables.vive), [hybrid covariance and Levinson
recursion](../celp/backward.vive), and [synthesis filter](../celp/synthesis.vive).

The native adapter allocates FFmpeg frames and decoder storage. FFmpeg's
one-time initializer builds the shared derived tables. The checked scalar
product keeps its length as a run-time argument. Specializing it to a
five-element codebook changed two shape energies on M5.

Run from the Vive root with FFmpeg 8.1.1 and its FATE samples.

```sh
python3 ports/ffmpeg/g728/build.py stock --out "$BUILD" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/g728/build.py vive --out "$BUILD" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/g728/check.py --stock "$BUILD/stock" --checked "$BUILD/vive" \
  --samples "$FATE_SAMPLES" --out "$BUILD/public"
```

The check runs upstream `fate-g728` against the ITU vector. It compares every
decoded bit of the official binary32 output with stock and exercises all
1,024 shape/gain combinations under each rounding mode. Public API cases cover
packet grouping, truncated input, custom sample rates, allocation refusal,
retained frames, flushing and replay.
