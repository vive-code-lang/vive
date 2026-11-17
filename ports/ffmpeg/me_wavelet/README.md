# Snow forward wavelets and motion comparison

The Snow encoder uses the forward 5/3 or 9/7 transform to split a picture into
frequency bands. MPEG-4 and Snow can also use it during motion estimation. The
comparison transforms a block of pixel differences and weights the energy in
each band. FFmpeg selects these metrics with `-cmp 11` (5/3) and `-cmp 12`
(9/7). Both uses call the same [Surface transform](wavelet.vive).

Each row splits into low and high coefficients. Vertical lifting stages start
one row apart, so a stage can reuse the preceding stage’s output while it is
still in the row window. Each decomposition level halves the active width and
height and doubles the row stride. The metric accepts 8×8, 16×16 and 32×32
blocks. The 32×32 callbacks are also public to Snow’s iterative motion search.

FFmpeg supplies frame storage and installs the [callback table](me_wavelet_adapter.h).
The [inverse transform and row pool](../snow_inverse/README.md) reconstruct
reference pictures and decoded slices.

## Qualification

Use FFmpeg 8.1.1 at revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`,
with `ARCHIVE` pointing to the pinned source tarball and `OUT` to a scratch directory.

```sh
port=ports/ffmpeg/me_wavelet
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/vive" "$OUT/link/libvive_me_wavelet.a"
```

The [direct differential](check.c) compares every output and work-row
coefficient across 384 shapes, decomposition depths and row layouts. It also
checks the big-endian representation and all six registered scores over 2,304
blocks. The [encoder differential](check.py) matches MPEG-4 4MV and Snow
iterative motion search against stock with both native and portable CPU
dispatch. All 12 encodes and 120 decoded frames matched their host’s stock
build. The encoded packets totaled 269,324 bytes on Apple M5 Max and 269,392
bytes on Intel Xeon Platinum 8573C with Clang 18.
