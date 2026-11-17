# TEA and XTEA

[`cipher.vive`](cipher.vive) implements the public AVUtil TEA and XTEA
operations. TEA uses the caller's round count. XTEA uses 32 cycles and
supports both big- and little-endian keys and blocks. Both ciphers share
the same ECB and CBC traversal. FFmpeg retains its allocation functions,
public context layouts, and `av_tea_size`.

A CBC encrypt writes the XOR one byte at a time. A CBC decrypt saves the
incoming ciphertext to the IV before publishing plaintext. These orders
matter when callers reuse a buffer. The [adapter](tea_adapter.h) projects
overlapping source bytes back into the writable destination. If a key or IV
alias crosses writable storage, it preserves the relative positions of the
key, input block, output block and IV in a bounded stack buffer. The same
Surface worker performs the operation in either case.

Apply [the patch](ffmpeg.patch) and configure FFmpeg with
`--enable-libvive-tea` and the headers and archive from
[the package](../../upstream/packages/tea.py). To compare either native
delivery against the pinned library, point the checker at the original
source and a configured stock build containing `libavutil/libavutil.a`.

```sh
python3 ports/ffmpeg/avutil/tea/check.py --source "$ffmpeg" --build "$stock_build"
python3 ports/ffmpeg/avutil/tea/check.py --source "$ffmpeg" --build "$stock_build" --local-exports
```

Both deliveries passed FFmpeg's original TEA/XTEA vector and CBC tests,
three all-zero key/plaintext vectors, and 1,851 comparisons of state, block
bytes, continuations and aliases on Apple M5 Max and Intel Xeon Platinum
8573C. The Xeon compiled the M5 Surface exports against an assembly-enabled
stock build.

Two original FFmpeg consumers also ran on M5.

- The Audible AA demuxer matched the pinned control on 5,263 decrypted payload
  bytes and all 277 packet entries in the upstream `fate-aa-demux` reference.
  The input was [FFmpeg's FATE AA sample](https://fate-suite.ffmpeg.org/aa/bush.aa).
- A build with the RTMPE protocol enabled called `ff_rtmpe_encrypt_sig` for
  1,024 type-8 handshake signatures across all 15 selectable key indices.
  Every 32-byte signature matched the pinned XTEA control.

The [original notices](NOTICE) credit Vesselin Bontchev for TEA and Samuel
Pitoiset for XTEA, based on David Wheeler and Roger Needham's designs.
