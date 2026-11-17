# HEVC inter prediction units

[inter.vive](inter.vive) controls each inter prediction unit's CABAC syntax, merge or explicit motion derivation, per-picture motion-grid writes, reference binding and weighted or unweighted rendering. It waits for a reference row only when frame threading is active. FFmpeg's missing-reference behavior preserves the grid update and any earlier wait on the first reference. The checked MC wrappers consume the chosen planes, coordinates, vectors and weights.

The adapter binds the decoder's CABAC and motion-candidate services, progress frames, picture planes and native MvField layout. The four motion-compensation entry points keep FFmpeg's calling convention so the inter controller can run with either the stock DSP or the Surface providers.

Set `ARCHIVE` to the pinned FFmpeg source tarball and `OUT` to a scratch directory. Run from the repository root.

```sh
P=ports/ffmpeg/h26x/hevc_inter_unit
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
```

The direct comparison runs the original prediction unit and the Surface controller with the same CABAC answers and motion candidates. It compares grid bytes, retained PU state and the arguments and order of their decoder calls, including missing references and frame-thread waits. The upstream HEVC conformance tests exercise the real services through the public decoder.
