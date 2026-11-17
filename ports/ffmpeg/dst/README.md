# Direct Stream Transfer decoder

DST stores one-bit Direct Stream Digital (DSD) audio. Each compressed frame maps its channels to filters and probability tables. The decoder predicts the next DSD bit from 128 bits of history, decodes its arithmetic residual, and passes the reconstructed bytes to the shared DSD-to-PCM filter. The FFmpeg registration returns packed floats. The filter history survives across packets. [Frame handling](decoder.vive) · [Mapping and filter tables](tables.vive) · [Arithmetic decoding](arithmetic.vive)

The uncoded packet form copies its payload into the beginning of the output allocation. The DSD filter reads one byte per float at its interleaved channel stride. This preserves FFmpeg 8.1.1's behavior for short payloads and reused frame buffers. The AVCodec adapter borrows that storage directly. [Registered callbacks](host.h)

Enable `--enable-libvive-dst` in the normal FFmpeg build. Enable `--enable-libvive-dsd` as well to use the Surface DSD filter. Run the registered decoder checks with two configured FFmpeg builds and the upstream FATE sample directory.

```sh
python3 ports/ffmpeg/dst/check.py --stock /path/to/stock --candidate /path/to/checked \
  --samples /path/to/fate-suite --out /tmp/dst-check
```

The packet writer starts with known DSD bits and works backwards through arithmetic intervals to produce valid DST. The tests compare the float samples with the independent raw DSD decoder and compare allocation, diagnostics, retained frames and error recovery with stock DST. `fate-dsf-dst` also checks a DSDIFF recording against its separately distributed PCM reference. [Packet writer](fixtures.py) · [Public API client](api.c)

Derived from FFmpeg's DST decoder, copyright 2014 Peter Ross, under LGPL-2.1-or-later.
