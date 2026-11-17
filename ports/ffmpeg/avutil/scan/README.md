# Formatted input

FFmpeg uses `av_sscanf` to read PFM image scales, LRC subtitle timestamps, and audio filter options. Configure the pinned FFmpeg build with `--enable-libvive-scanf` to link the checked implementation. The public C signature and assignment rules are the ones from FFmpeg 8.1.1.

`driver.vive` walks the format and input together. `format.vive` parses field widths, pointer positions, length modifiers, and scansets. The driver reads the live underlying bytes because a variadic output may overlap the input or the format. It retains the input window already exposed to a conversion, including when an assignment changes a terminator. A numerical conversion asks for another window only when it reads beyond this one.

`integer.vive` handles bases, signs, saturation, and the consumed suffix. `float.vive` selects decimal, hexadecimal, infinity, or NaN conversion. `decimal.vive` rounds using a caller-owned array of 128 base-billion limbs; `hex.vive` retains significant bits and the discarded tail. Both preserve the host rounding mode and return the end position and any error to publish. `driver_policy.vive` compiles its sign-times-zero and decimal exponent-limit expressions with the same C flags as the calling FFmpeg library. This matters to signed zero and floating-point exception flags.

The C adapter owns the actual variadic list, assigns to the native pointer type, exposes bounded views, and sets `errno`. The shared library math interface supplies `scalbn`. The scanners and their arithmetic derive from FFmpeg's musl implementation. Its license is in [NOTICE](NOTICE).

For two configured builds, run the public comparison and the real FFmpeg/ffprobe callers from the repository root:

```sh
python3 ports/ffmpeg/avutil/scan/check.py \
  --stock /path/to/stock --vive /path/to/checked \
  --library /path/to/libvive_scanf.a --work /tmp/vive-scan-check
```

The public comparison covers assignment counts, errno, floating-point exceptions, positional and suppressed fields, partial writes, and overlapping buffers. The application cases exercise decimal and hexadecimal PFM scales, rejected scales, LRC packet times, and echo and delay output samples. Upstream's `fate-filter-aecho`, `fate-filter-adelay`, and `fate-lavf-grayf32le.pfm` also use the registered scanner.
