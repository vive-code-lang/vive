# libavutil Base64

`av_base64_encode` and `av_base64_decode` use the shared Surface standard
library for disjoint buffers. When buffers overlap, the worker reads one
quantum before writing it so later reads observe prior writes. A full decode
quantum may clear the spare output byte. Padding or NUL ends decoding, and any
other invalid byte returns `AVERROR_INVALIDDATA` after any partial writes.
The native boundary describes the C strings and their overlapping ranges.

The libavutil option is `--enable-libvive-base64`. The combined build includes
the data protocol so a stream-copy test exercises the registered caller.
With stock and Vive builds in `$B/stock` and `$B/vive`, run from the
repository root:

```sh
make -C "$B/stock" fate-base64
make -C "$B/vive" fate-base64
cc -shared "$B/stock/libavutil/base64.o" -o "$B/stock-base64.so"
cc -shared "$B/vive/libavutil/base64.o" "$B/link/libvive_base64.a" -o "$B/vive-base64.so"
python3 ports/ffmpeg/avutil/base64/check.py "$B/stock-base64.so" "$B/vive-base64.so" \
  --commands "$B/stock/ffmpeg" "$B/vive/ffmpeg"
```

The differential compares the public return value and every byte of the
backing allocation, including errors, overlapping output, validation with a
null destination and capacities around complete and partial quanta.
