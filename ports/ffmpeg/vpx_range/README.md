# VPx arithmetic reader

VP5 through VP9 share the FFmpeg range-coder ABI. The decoder keeps a normalized interval, a 32-bit code word, a signed refill counter and an input pointer. Each binary decision normalizes the interval, refills two bytes when needed, then selects the lower or upper subinterval using the bit probability. Probabilistic, branch-oriented and equiprobable reads use the same Surface operation. The standalone VP8 byte reader shares the interval split. [Range state](range.vive) · [Interval arithmetic](interval.vive) · [FFmpeg binding](vpx_checked.h)

The logical end and the accessible padded bytes are distinct. Opening a one-byte partition still reads three bytes from its padded prefix. A refill with one logical byte left reads the next two accessible bytes, matching FFmpeg's pointer and bit-register transitions. An empty or refused input preserves the existing code word. The ARMv6 coefficient reader selects the generic coefficient loop when this provider is enabled so that it uses the same arithmetic reader.

```sh
python3 ports/ffmpeg/vpx_range/check.py --stock "$BUILD/stock" --vive "$BUILD/vive" \
  --samples "$FATE_SAMPLES" --work /tmp/check-vpx-range
```

The check compares every observable register after 796,672 initializations, reads, renormalizations and end checks across all byte probabilities, including odd-sized and truncated input. It also compares decoded VP5, VP6, VP8 and VP9 pixels in stock and Surface builds. [State probe](check.c)
