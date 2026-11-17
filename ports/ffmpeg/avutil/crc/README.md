# Polynomial CRCs

Surface implements FFmpeg’s eight public CRCs and its caller-defined polynomials of widths 8 through 32. The 257-word table holds one transition per byte. A 1,024-word table can also hold transitions for four-byte updates. The checked initializer preserves the public table image, including untouched words in small builds and the compact polynomial descriptor that enabled x86 callers can inspect.

FFmpeg owns the static storage and one-time initialization of built-in tables. The selected table controls subsequent updates even if the caller changes its CPU flags. The Arm IEEE CRC uses the native instruction module in the Vive standard library. The checked x86 update interprets the polynomial in its folding descriptor.

Run the same public client against independent stock and checked builds. The transcript includes full table images, refused initializers, unaligned input, split streams and full-width incoming seeds. Select a single arm with arguments such as `native custom` or `software tables` when debugging a difference.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/crc/registered.c \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-crc
make -C "$BUILD/vive" fate-crc
```
