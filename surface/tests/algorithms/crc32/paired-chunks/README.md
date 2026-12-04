# Check two PNG chunks

The FFmpeg [PNG file reader](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/png_file.vive) checks a stored CRC against a four-byte chunk type and its payload. This client validates two complete chunks and reports the first invalid one in file order. A good pair returns `Ok(2)`. An invalid first or second chunk returns `Err(1)` or `Err(2)`. The foreground can choose that result after both pure validations finish.

The input literals use `tRNS`, `PLTE`, `IDAT` and `IEND` records drawn from the [PNG reader fixtures](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/png_file_check.py). Each worker receives up to eight type/payload octets packed low byte first in a word, the octet count, and the stored CRC. The original reader accepts bytes and reads the CRC in network byte order. The small projection excludes framing, image decoding and arbitrary-length chunks.

The [eight literal histories](chunks.tsv) were frozen using Python’s `zlib.crc32` before writing the Source comparator. They exercise valid, individually corrupt, jointly corrupt, identical and reversed chunks. The `launched` column describes the client policy if both chunks are validated. The `refused` column records the application error on a single launch refusal. The sequential control has no launch capability.

The replay exports the [local Core checksum](png_crc.vive) as its control. Build the pinned Core tools, then run from the repository root.

```sh
python3 surface/tests/algorithms/crc32/paired-chunks/replay.py --lake /path/to/pinned/lake
```

On M5 Max (Apple Clang) and Linux x86-64 (Xeon Platinum 8573C, Clang 18.1.3), the original exported `png_file_crc` and zlib agreed with all 16 per-chunk checks. Core Reference and native C matched all eight sequential client results in both inline and shared modes. This reuses the existing Surface CRC algorithm as a worker and covers only the client’s error-selection policy. The scoped client below uses the same histories.

## Scoped client

`verify_scoped` starts the right checksum in a child, computes the left checksum in the foreground and awaits the child. On success, the left contributes bit 0 and the right bit 1 at the join. This preserves the application’s first-invalid-in-file-order policy. In particular, a completed pair with two bad CRCs returns the raw result `Ok(0)` and the caller reports `Err(1)`. A thread that cannot start returns the distinct raw result `Err(0)`, which the caller maps to `Err(3)`.

From a Linux checkout with pinned Core tools, use the maintained launch observer via the public `build-lib` SDK:

```sh
python3 surface/tests/algorithms/crc32/paired-chunks/replay.py --scoped-linux --cc clang
```

At `a711d22df`, each Linux Clang 18 SDK (inline and shared) ran the eight original histories in both launch conditions. The 16 accepted calls each created, entered, returned and joined one child. The other 16 calls each attempted a launch and received a real kernel `EAGAIN`, with no child start or join. The caller checked the raw tag/word, chosen application result and thread counters for each invocation. The test runs every refusal in a fresh process. The M5 Core Reference and by-value C header independently reproduced all eight joined masks per mode. These runs cover value routing and launch refusal. They supply no thread scheduling or speed comparison.
