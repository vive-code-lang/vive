# Lagged Fibonacci random numbers

FFmpeg uses this generator for repeatable noise and for codec state. Configure `--enable-libvive-lfg` to build its two integer recurrences, both initializers and the Box–Muller Gaussian sampler with Surface. The selected public header resolves `av_lfg_get` and `av_mlfg_get` through the same checked generator used by FFmpeg itself. Existing clients can keep allocating `AVLFG` in place.

The [seed code](lfg.vive) uses the stdlib MD5 block for sixteen-byte seed records and the unreflected IEEE CRC recurrence for arbitrary seed data. The binary initializer reads the live source when it overlaps the destination state. The [Gaussian sampler](gaussian.vive) draws from the additive generator until the point falls inside the unit circle.

Run `make fate-lfg` in the configured FFmpeg build. The public differential compares long mixed draw streams, overlapping seeds, floating-point rounding modes and rejection draws:

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/lfg/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-lfg
```
