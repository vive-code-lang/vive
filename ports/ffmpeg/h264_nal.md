# H.264 and HEVC NAL extraction

The optional FFmpeg 8.1.1 flag `--enable-libvive-nal` uses Vive to locate Annex B start codes, measure and unescape NAL payloads, and determine the useful bit length. With the option disabled, FFmpeg builds its stock C parser. FFmpeg owns packet allocation, reference-counted buffers, padding, NAL headers, slice decoding, prediction, transforms and filtering. [Pinned upstream source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h2645_parse.c)

## Buffer interface

The four checked exports take a read-only byte view and return a word on success.

| Export | Result |
| --- | --- |
| `vive_h264_nal_next` | Byte offset after the first `00 00 01`, or the input length. |
| `vive_h264_nal_plan` | Low 32 bits hold consumed raw bytes. High 32 bits hold unescaped bytes. The input must fit FFmpeg’s signed packet length. |
| `vive_h264_nal_unpack` | Copies the raw prefix selected by the planner into a disjoint destination. Returns its unescaped length. When requested, a second disjoint view receives LE32 offsets of the decoded byte immediately before each escape. Both destinations are scratch until success. |
| `vive_h264_nal_bits` | Useful bits after the specified header minimum and trailing-zero policy. |

For a clean packet under FFmpeg’s small-padding policy, the adapter returns the original pointer. Forced copy and escaped payloads use FFmpeg’s RBSP allocation. The adapter zeros its bit-reader padding, advances workspace by the raw length and grows the optional skipped-position list with FFmpeg’s allocator. It converts positions to native `int` on big-endian builds. The source has the pinned parser’s behavior for damaged input, including `00 00 02` after an earlier escape and an absent stop bit. [Checked implementation](h264_nal.vive) · [Host adapter](upstream/h264_nal_adapter.h)

The parser skips sixteen candidate start positions when all eight odd-indexed bytes are nonzero. Every adjacent pair starting in the group includes one of those offsets. Two checked, unaligned `u64le` reads test the eight bytes, and the remaining short tail uses individual checked bytes. Escaped payloads copy the uninterrupted ranges between escapes. [Packed scan results and reproduction](results/h264/README.md)

## Reproduce

Run from the Vive repository root with the pinned FFmpeg archive in the local research cache.

```sh
python3 ports/ffmpeg/upstream/h264_nal_build.py
python3 ports/ffmpeg/h264_nal_check.py
```

The direct test compiles probes against both configured FFmpeg trees. It compares 12,160 directed and seeded cases for bytes, raw and bit lengths, positions, borrowing, backing allocation advance and padding. It forces a real skipped-position reallocation to fail in both builds. A self-contained H.264 stream contains three independently reset I_PCM frames with known YUV samples. A relink with a refusing planner must fail to decode it.

Pass `--encoder /path/to/ffmpeg` with libx264 and libx265 to reproduce four 16-frame inputs. Each encoder writes Annex B and length-prefixed MP4 from the same deterministic 64×64 YUV source. FFmpeg 8.1.1 serves as both stock decoder and substitution host regardless of the fixture encoder version. `--sanitize` rebuilds both parser bodies for 20,000 calls each with AddressSanitizer and UndefinedBehaviorSanitizer. `--timing --report results.json` records paired nanoseconds per call for extraction and bit length on warm buffers with reused storage, equivalent padding and equal result sums. [Fixtures and runner](h264_nal_check.py)

The first release scanned the eight odd-indexed bytes individually. On Apple M5 Max with Clang 21, its three-frame H.264 stream produced all 1,152 expected YUV bytes. All four additional streams matched stock FFmpeg byte for byte, 98,304 decoded YUV bytes apiece. The table shows that release’s median paired Vive/stock time for extraction and bit length. [Original scalar source](https://github.com/vive-code-lang/vive/blob/56999925f08831f07655bcd2d8e1b23dc22f0f37/ports/ffmpeg/h264_nal.vive) · [Original raw pairs and decoder results](h264_nal_results.json)

| Raw NAL | Forced copy | Borrow allowed |
| --- | ---: | ---: |
| 24 bytes, no escaping | 1.53× | 1.70× |
| 8,192 bytes, no escaping | 1.60× | 1.73× |
| 8,192 bytes with 40 escapes | 0.94× | 0.93× |

The build patch contains LGPL-licensed context from the pinned FFmpeg source. The optional configuration selects FFmpeg’s version 3 license mode. [Upstream license files](upstream/licenses)

Use the direct NAL comparison for scanner and unescape changes, then replay the registered decoder cases when changing the FFmpeg adapter. The checked exports do not replace H.264 or HEVC slice decoding.
