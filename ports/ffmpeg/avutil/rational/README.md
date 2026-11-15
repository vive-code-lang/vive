# Public rational arithmetic

Enable `--enable-libvive-rational` to replace the ten out-of-line FFmpeg 8.1.1 rational functions with Vive implementations. The public C signatures and `AVRational` layout are unchanged. Enable the provider with `--enable-libvive-rational`. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.c) · [License](../../upstream/licenses/COPYING.LGPLv2.1)

| Functions | Work in Vive |
| --- | --- |
| `av_reduce`, `av_mul_q`, `av_div_q`, `av_add_q`, `av_sub_q` | Compute signed products and sums, then reduce by continued fractions. Exact ties keep the previous convergent. |
| `av_nearer_q`, `av_find_nearest_q_idx` | Compare the bounds around the midpoint and keep the first index on ties. The C adapter locates the list terminator before borrowing its bounded span. |
| `av_gcd_q` | Compute the numerator GCD and denominator LCM, applying the caller’s strict denominator limit. If both denominators are zero, return the caller’s default. Upstream C divides by zero on this input. |
| `av_q2intfloat` | Normalize and round to the exact binary32 payload, including the FFmpeg infinity and NaN encodings. |
| `av_d2q` | Convert the input binary64 value in the calling thread’s supported default floating-point environment. The original FFmpeg calculation runs when the export declines another environment. |

The four inline helpers `av_make_q`, `av_cmp_q`, `av_inv_q` and `av_q2d` stay in the upstream header. The provider uses the existing checked timestamp rescaler. The timestamp step and standalone probe also import the checked reducer. [FFmpeg public header](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.h)

## Linux qualification

Each build exercised 133,119 individual public calls. Both unmodified stock compilers agreed on all but five binary32 encodings. Upstream normalizes the numerator by negating a signed `int`. Negating `INT_MIN` overflows. The checked result on the five inputs follows the observed GCC 13 result. The tests independently pin the checked bits and record the stock Clang 18 results. The tests also compare 12,592 sets of binary64 exception flags, eleven thread environments and 1,002 lists in both byte orders. The native public ABI ran on little-endian Linux x86-64.

With upward rounding, native `av_d2q` can round its scaled value to `2^63` before casting it to `int64_t`. The selected fallback explicitly raises the invalid exception and uses the same integer result as both reference builds on x86-64. The two binary64 inputs immediately below 2 and 2³¹ exercised this path at four bounds. The direct checked export declined these environments without touching the output pair.

Freshly configured FFmpeg and FFprobe matched six rawvideo rates over files and pipes, the IRCAM header and PCM payload, untile framecrc and an MPEG-1 bitstream. Five independent changes to Vive source changed the corresponding output fields. The configured build also passed FFmpeg’s rational test and all 41 available `fate-libavutil` targets. The shared reducer’s timestamp and standalone-probe consumers ran in ordinary and sanitizer builds. [Results and exact coverage](linux-public.json)

## Reproduce

Build `nativeC` from this tree with `lake build nativeC` in `core`. Use FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` for the reference build. Set `NATIVE` to the compiler executable, `STOCK` to the reference FFmpeg build directory and `WORK` to a local output directory. The reference build needs the FFmpeg and FFprobe programs, the rawvideo and PCM inputs, IRCAM and MPEG-1 output, framecrc and the untile filter for all the commands below. Run them from this directory.

```sh
python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/normal"
python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/san" --sanitize
for mode in rate float binary32 nearest gcd; do
  python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" \
    --out "$WORK/$mode" "--mutate-$mode"
done

base=4437e901d9975a1a5adaf8e829efef90df9e23be
for build in normal san; do
  case "$build" in normal) set -- ;; san) set -- --sanitize ;; esac
  python3 check.py --stock "$STOCK" --checked "$WORK/$build" \
    --mutant "$WORK/rate" --float-mutant "$WORK/float" --work "$WORK/check-$build" \
    --compiler-revision "$base" --ieee-revision "$base" --report "$WORK/$build.json" "$@"
  python3 registered.py --stock "$STOCK" --checked "$WORK/$build" \
    --binary32 "$WORK/binary32" --nearest "$WORK/nearest" --gcd "$WORK/gcd" \
    --report "$WORK/registered-$build.json"
done
```

For a fresh configured build, apply `ffmpeg.patch` to the same FFmpeg source and pass `--enable-libvive-rational --extra-cflags="-I$WORK/normal" --extra-ldflags="-L$WORK/normal"` to its configure script. Build and run `libavutil/tests/rational` alongside the two public tools. [Linux results](linux-public.json)
