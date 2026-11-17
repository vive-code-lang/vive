# AES in libavutil

FFmpeg's public `av_aes_alloc`, `av_aes_init` and `av_aes_crypt` use the
same context size, key schedule and callback ABI. [`aes.vive`](aes.vive)
implements the 128-, 192- and 256-bit key schedules, forward and inverse
rounds, ECB and CBC. It reads and publishes the two scratch blocks in their
original order. Source and destination can coincide or partially overlap.
The adapter binds the original addresses to checked byte views. If a key,
data or IV range overlaps the mutable context, it preserves that relationship
in a small per-block workspace.

Build the pinned FFmpeg source with [the registration patch](ffmpeg.patch),
`--enable-libvive-aes`, and the checked provider's include and link paths.
The AVUtil package builder supports an external archive and co-compilation
in `libavutil/aes.c`. FFmpeg keeps its x86 AES-NI callback selection. The
Surface key schedule supplies either callback.

```sh
python3 ports/ffmpeg/avutil/aes/check.py --stock "$configured_stock"
python3 ports/ffmpeg/avutil/aes/check.py --stock "$configured_stock" --local-exports --sanitize
```

Both forms passed FFmpeg's original AES program, the FIPS 197 Appendix C
examples at all three key sizes, and 3,213 public-API comparisons on Apple
M5 Max and Intel Xeon Platinum 8573C. The comparisons check the resulting
bytes, IV, schedule and scratch state, including calls with overlapping
ranges. UBSan covered the co-compiled worker and its C adapter on M5. The
Xeon compiled and ran the C exports from the M5 Surface frontend.

A separate Xeon build used NASM 2.16.01. Enabling CPU autodetection switched
all six key-size/direction callbacks to AES-NI and passed the standard
encryption/decryption vectors. The final provider and checked `crypto:` URL
implementation also passed 32 URL histories with hardware dispatch and the
same 32 with portable dispatch forced. Both FFmpeg commands matched the
independent OpenSSL CBC stream and the stock program's diagnostics.
