# Public rational arithmetic

Enable `--enable-libvive-rational` to replace the ten out-of-line FFmpeg 8.1.1 rational functions with Vive implementations. The public C signatures and `AVRational` layout are unchanged. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.c) · [License](../../upstream/licenses/COPYING.LGPLv2.1)

| Functions | Work in Vive |
| --- | --- |
| `av_reduce`, `av_mul_q`, `av_div_q`, `av_add_q`, `av_sub_q` | Compute signed products and sums, then reduce by continued fractions. Exact ties keep the previous convergent. |
| `av_nearer_q`, `av_find_nearest_q_idx` | Compare the bounds around the midpoint and keep the first index on ties. The C adapter locates the list terminator before borrowing its bounded span. |
| `av_gcd_q` | Compute the numerator GCD and denominator LCM, applying the caller’s strict denominator limit. If both denominators are zero, return the caller’s default. Upstream C divides by zero on this input. |
| `av_q2intfloat` | Normalize and round to the exact binary32 payload, including the FFmpeg infinity and NaN encodings. |
| `av_d2q` | Scale and round the binary64 input under the caller’s floating-point controls, convert the floored value to a signed word, and reduce the fraction. |

The four inline helpers `av_make_q`, `av_cmp_q`, `av_inv_q` and `av_q2d` stay in the upstream header. The provider uses the existing checked timestamp rescaler. The timestamp step and standalone probe also import the checked reducer. [FFmpeg public header](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.h)

## Numerical and media coverage

The checked binary64 conversion preserves the host’s exception flags. For example, the binary64 value just below 2 can scale to 2⁶³ under upward rounding. The standard library uses the CPU’s floor-to-integer instruction sequence so arm64 produces `INT64_MAX` and x86-64 produces `INT64_MIN`. Both raise the invalid-operation flag. [Native conversions](../../../../core/std/native/float_to_int.vive)

On Apple M5 and Linux Xeon, 12,592 binary64 cases matched stock FFmpeg 8.1.1 on the fraction, rounding mode and sticky flags. The public test also exercised 133,119 rational calls, including four rounding modes on both hosts and seven additional x86 floating environments. The checked binary32 encoder uses wide magnitudes. All 20,049 binary32 outputs matched Apple’s stock build. Six Xeon comparisons with `INT_MIN` as the denominator differed where the upstream C negates a signed `INT_MIN`, which overflows. The test checks those six outputs against an independent numeric expectation.

Registered FFmpeg and FFprobe matched stock on six rawvideo rates over files and pipes, an IRCAM header and PCM payload, untile frame checksums and an MPEG-1 bitstream. An earlier Linux qualification retains its compiler revisions, mutation experiments and 41 `fate-libavutil` targets. [Historical Linux receipt](linux-public.json)

## Reproduce

Build `nativeC` from this tree with `lake build nativeC` in `core`. Use FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` for the reference build. Set `NATIVE` to the compiler executable, `STOCK` to the reference FFmpeg build directory and `WORK` to a local output directory. The reference build needs the FFmpeg and FFprobe programs, the rawvideo and PCM inputs, IRCAM and MPEG-1 output, framecrc and the untile filter for all the commands below. Run them from this directory.

```sh
python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/normal"
python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/san" --sanitize
for mode in rate float binary32 nearest gcd; do
  python3 build.py --stock-build "$STOCK" --native-c "$NATIVE" \
    --out "$WORK/$mode" "--mutate-$mode"
done

base=${VIVE_REVISION}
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
