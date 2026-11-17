# Stateful RC4

FFmpeg's `av_rc4_init` and `av_rc4_crypt` call [the Surface key schedule and
stream generator](rc4.vive). The FFmpeg allocator and public `AVRC4` layout
stay native. Callers can resume a saved context and request a raw keystream
by passing a null input. ASF and encrypted RTMP use this API.

The adapter exposes each writable byte through one view. When source,
destination or the permutation overlap, the worker reads the current bytes
in that view. This preserves the order of observable writes, including
forward partial overlap.

Enable `--enable-libvive-rc4` in the checked FFmpeg build. From the repository
root, run the public differential with a configured, built stock checkout.

```sh
python3 ports/ffmpeg/avutil/rc4/check.py /path/to/stock/build
```

All 730 public API traces matched on Apple M5 Max and Intel Xeon Platinum
8573C. The Xeon compiled the M5 Surface exports against an assembly-enabled
stock build. The differential compares the complete state, output and
surrounding bytes after a continuation call. It also checks the published
40-bit-key keystream at offsets 0 and 4096. [RFC 6229](https://www.rfc-editor.org/rfc/rfc6229#section-2)

The port derives from FFmpeg's `libavutil/rc4.c`, copyright 2007 Reimar
Doeffinger, based on LibTomCrypt by Tom St Denis. [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
