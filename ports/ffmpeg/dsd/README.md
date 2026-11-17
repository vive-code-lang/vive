# Direct Stream Digital

The symmetric 96-tap FIR combines the newest eight DSD bits with 88 bits of
history. The initializer builds six banks of 256 lookup sums for each input
bit order. It performs additions in FFmpeg's order and rounds the final
binary64 sum to binary32. [Filter and lookup tables](translate.vive)

The four raw DSD decoders select each channel's first byte and byte stride
from its packet layout. DST calls the same filter on DSD bytes interleaved
inside the AVFrame it overwrites with floating-point samples. Both cases
use the same sample calculation. [Decoder](decoder.vive) · [Buffer projection](translate_adapter.h)

Enable `--enable-libvive-dsd` with the raw DSD decoders or DST. The check
below compares per-channel histories, both bit orders, signed and zero
strides, allocation failures, rounding modes and official PCM with FFmpeg.

```sh
python3 ports/ffmpeg/dsd/check.py --stock /tmp/stock --checked /tmp/checked \
  --link /tmp/checked-link --samples /path/to/fate/samples --out /tmp/dsd-check
```

The filter derives from FFmpeg's 2014 implementation by Peter Ross, based
on the BSD-licensed dsd2pcm by Sebastian Gesemann (2009, 2011). The port
retains FFmpeg's LGPL-2.1-or-later terms. [License](../upstream/licenses/COPYING.LGPLv2.1)
