# Incremental MD5 for FLAC

The [MD5 module](../../std/md5.vive) implements the RFC 1321 byte-message transform used by FLAC STREAMINFO. The FLAC checksum covers samples from every channel, interleaved per sample and serialized little-endian. Non-byte-aligned signed samples are sign-extended to the next whole byte. A stereo S16LE frame contributes the two bytes of its left sample followed by the two bytes of its right sample. An all-zero metadata field means the checksum is unknown. The checksum of an empty seekable stream is `d41d8cd98f00b204e9800998ecf8427e`. [Ronald Rivest, RFC 1321 §§3 and A.5](https://www.rfc-editor.org/rfc/rfc1321.html#section-3) · [FLAC STREAMINFO, RFC 9639 §8.2](https://www.rfc-editor.org/rfc/rfc9639.html#section-8.2)

| Checked export | Successful scalar result |
|---|---|
| `md5_init(ctx)` | 88 state bytes initialized |
| `md5_update(ctx, input)` | Input bytes consumed, including zero |
| `md5_final(ctx, digest)` | 16 output bytes |

The caller owns an 88-byte context and a separate 16-byte digest. Each native byte view is passed as a pointer and byte length. Each function returns a success flag and writes its scalar result through the final argument. Pass chunks in order; updates may split any byte position. Full blocks are processed from their input view. The context holds the four little-endian chaining words, the 64-bit byte count, and up to 63 input bytes. Finalization uses that space for padding, so initialize the context again before starting another stream.

## Check one digest

From `core/`, after building the [Core tools](../README.md), run the reference fixture.

```sh
lake env lean --run bench/md5/Reference.lean
```

Success reports that the full and split RFC messages, refusal and zero attempted allocations passed. For the native media checks, fetch the test driver with `./benchmarks/bench inputs ffmpeg` from the repository root. Set `FFMPEG` to the path to the pinned FFmpeg 8.1.1 executable with its companion `ffprobe` alongside it. Run `python3 bench/md5/check.py --reference "$FFMPEG"` from `core/`. The native checker aborts on any owned allocation. It checks seven published RFC vectors, the one-million-`a` message, 671 splits around the padding boundary, 35 seeded streams and refusal without changes to caller data. It also reads STREAMINFO from five seekable FFmpeg 8.1.1 files and compares the decoded PCM and checksum, covering empty, mono, stereo, 16-bit, 24-bit and multiframe streams. [Recorded native results](results.json)
