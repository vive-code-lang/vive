# Check two PNG chunks

The FFmpeg [PNG file reader](../../../../../ports/ffmpeg/png_file.vive) checks a stored CRC against a four-byte chunk type and its payload. This client validates two complete chunks and reports the first invalid one in file order. A good pair returns `Ok(2)`. An invalid first or second chunk returns `Err(1)` or `Err(2)`. The foreground can choose that result after both pure validations finish.

The input literals use `tRNS`, `PLTE`, `IDAT` and `IEND` records drawn from the [PNG reader fixtures](../../../../../ports/ffmpeg/png_file_check.py). Each worker receives up to eight type/payload octets packed low byte first in a word, the octet count, and the stored CRC. The original reader accepts bytes and reads the CRC in network byte order. The small projection excludes framing, image decoding and arbitrary-length chunks.

The [eight literal histories](chunks.tsv) were frozen using Python’s `zlib.crc32` before writing the Source comparator. They exercise valid, individually corrupt, jointly corrupt, identical and reversed chunks. The `launched` column describes the client policy if both chunks are validated. The `refused` column records the proposed application error for a single launch refusal. The sequential client has no launch capability.

Build the pinned Core tools, then run from the repository root:

```sh
python3 surface/tests/algorithms/crc32/paired-chunks/replay.py --lake /path/to/pinned/lake
```

On M5 Max (Apple Clang) and Linux x86-64 (Xeon Platinum 8573C, Clang 18.1.3), the original exported `png_file_crc` and zlib agreed with all 16 per-chunk checks. Core Reference and native C matched all eight sequential client results in both inline and shared modes. This reuses the existing Surface CRC algorithm as a worker and covers only the client’s error-selection policy. Source task initiation, real launch refusal, completion order and speedup require a concurrent implementation.
