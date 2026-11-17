# Public resampling vectors

Surface builds and normalizes the vectors returned by `sws_getGaussianVec`
and `sws_getDefaultFilter`. It also implements `sws_scaleVec` and
`sws_normalizeVec` for caller-supplied vectors. The public `SwsVector`
structure, allocator, deallocator and log callback use FFmpeg's ABI.

[Vector math](math.vive) computes Gaussian coefficients, handles signed
shifts, centers unequal-length vectors, and computes log display columns.
[Filter construction](default.vive) builds horizontal and vertical luma and
chroma filters in FFmpeg's allocation order. Sharpening adds a centered
identity vector. If an intermediate allocation fails, the affected vector
receives NaNs. Construction releases the partially built filter when its
final validity check fails.

The stock differential covers coefficient bits, null results, debug logs
and a public scaling call that consumes each returned default filter. A
second pair of libraries instruments individual vector allocations and
tracks their release. Build the stock and Surface configurations with
[`media_build.py`](../../upstream/media_build.py), then run

```sh
python3 ports/ffmpeg/swscale/vectors/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

When two distinct quiet NaNs multiply, Apple's stock build returns a
different operand's payload in a scalar lane and a vectorized lane. The
checker reports each differing result separately. It accepts the alternate
payload only after obtaining both exact bit patterns from the stock library
for the same operands in short and long vectors. Single-NaN cases still
compare byte for byte.
