# Blowfish

`--enable-libvive-blowfish` supplies FFmpeg's public Blowfish API from
[Surface](cipher.vive). Key setup installs the [initial P and S words](seed.vive)
and expands all 521 pairs in place. The public ECB entry and the ECB/CBC
buffer worker share the same sixteen Feistel rounds. FFmpeg retains its original
`AVBlowfish` allocation and layout. The C adapter maps borrowed memory and
publishes results in the original store order.

In-place and shifted input/output share a checked writable view. If the
expanded key or IV also aliases the data, the adapter maps the live ranges
of one block into a common span. Subsequent blocks observe the changed
bytes. The public key initializer preserves FFmpeg's order when its key
points into the schedule being expanded.

Run the public differential with a pinned FFmpeg source tree and a configured
stock build containing `libavutil/libavutil.a`.

```sh
python3 ports/ffmpeg/avutil/blowfish/check.py --source "$ffmpeg" --build "$stock"
python3 ports/ffmpeg/avutil/blowfish/check.py --source "$ffmpeg" --build "$stock" --local-exports
```

Both delivery modes passed FFmpeg's original variable-key and CBC vectors,
the all-zero vector, and 318 comparisons of complete schedule state, ECB
words, chained blocks and overlapping buffers on Apple M5 Max and Intel Xeon
Platinum 8573C. The Xeon compiled the M5 Surface exports against an
assembly-enabled stock build.

Pass `--rtmpe-build "$rtmpe"` to compare the registered RTMPE signature
routine against stock Blowfish and XTEA. An M5 build with the checked Blowfish,
TEA/XTEA and RC4 providers produced byte-identical output for 1,024 type-8
and 1,024 type-9 signatures, covering all 15 key indices in each path.
The test calls the original handshake function locally.

The [original notice](NOTICE) credits Samuel Pitoiset's implementation,
which was based on Paul Kocher's work.
