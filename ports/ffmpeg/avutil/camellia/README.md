# Camellia

Surface implements FFmpeg’s 128-, 192- and 256-bit key schedules, Feistel rounds, whitening, FL layers, ECB and CBC. The round function uses the single Camellia substitution table and computes the eight byte contributions directly. The registered C API allocates FFmpeg’s opaque context and passes the original byte ranges to the checked roots. Intersecting context, output, input and IV ranges share a checked byte view.

The Apple M5 Max build passed FFmpeg’s original Camellia known-answer and CBC test. The public client produced identical stock and Surface results over 1,563 cases and 1,604,968 transcript bytes. The separately linked and co-compiled roots both matched. The client checks the full initialized context, output and IV, including reinitialization, valid overlaps and rejected key widths.

Run the normal FFmpeg build with `--enable-libvive-camellia`, then compare it with a stock build.

```sh
make -C "$PRODUCT" fate-camellia
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/camellia/public.c \
  --stock "$STOCK" --vive "$PRODUCT" --work /tmp/vive-camellia-client
```

The Surface source and substitution table retain FFmpeg’s LGPL 2.1-or-later notice.
