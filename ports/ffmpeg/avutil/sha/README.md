# SHA streaming

FFmpeg's two SHA APIs share the [stream family](../../../../core/std/sha_stream.vive) with DefraDB. It retains the chaining words, byte count and one pending block. SHA-1 and SHA-256 can use the standard library's instruction workers. SHA-512 and the portable paths use the checked round functions. The byte count follows each consumer's convention. FFmpeg advances it through the padded message at finalization.

`av_sha_init` selects SHA-1, SHA-224 or SHA-256. `av_sha512_init` selects SHA-512/224, SHA-512/256, SHA-384 or SHA-512. The truncated algorithms have distinct initial words. The adapter preserves the exported context sizes and FFmpeg's allocation functions.

```sh
python3 ports/ffmpeg/avutil/sha/check.py "$OUT/stock" "$OUT/vive"
```

The public client tests unaligned input and output, lengths on either side of each padding boundary, and messages up to one mebibyte. Python's `hashlib` supplies the expected digest independently for all seven algorithms. The [shared stream test](../../../defradb/sha256/check_native.py) compares complete portable and accelerated contexts, including the schedule and refused operations.
