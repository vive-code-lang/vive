# Resampler filter banks

The built-in FFmpeg resampler builds cubic, Blackman–Nuttall and Kaiser FIR
banks in Surface. The same builder serves initial configuration and the
larger bank requested by clock compensation. It writes native-endian S16,
S32, float or double coefficients, including the mirrored phases and the
rotated terminal phase used for linear interpolation. [Coefficient builder](coefficients.vive) · [Window functions](window.vive)

The rate plan reduces the input and output clocks exactly, chooses the phase
count and computes the signed starting position. Reinitializing the same
configuration reuses its bank and resets its clock. FFmpeg owns allocation and
the public context. The native math library supplies sine, cosine, square
root and integer rounding. Kaiser uses libavutil’s Bessel API, including the
checked implementation when enabled. Window polynomials use
the multiply-add rounding selected by the host FFmpeg build. [Rate plan](plan.vive) · [ABI adapter](swr_bank_adapter.h)

Run the differential against configured stock and Surface builds. It compares
all coefficient bytes, including padding, along with the clock through bank
reuse, geometry changes and compensation. Each case runs under all four IEEE
rounding modes and compares the caller-visible sticky exceptions. Allocation refusal, retry and an
unrepresentable rational clock run in separate processes for each build.

```sh
python3 ports/ffmpeg/swresample/bank/check.py \
  --source "$WORK/src-stock" --stock "$WORK/stock" --surface "$WORK/vive" \
  --archive "$WORK/link-vive/libvive_swr.a"
```

The Surface equations and adapter derive from FFmpeg 8.1.1
`libswresample/resample.c`, copyright 2004–2012 Michael Niedermayer, under
LGPL-2.1-or-later. [Upstream license](../../upstream/licenses/COPYING.LGPLv2.1)
