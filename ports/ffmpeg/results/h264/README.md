# Packed reads in the FFmpeg NAL parser

The Vive parser now reads two unaligned little-endian words and checks the odd-indexed bytes in each. A group with no odd-indexed zero cannot contain the start of a pair of zeros. All sixteen candidate positions can then be skipped. The scalar release checked the same eight positions one byte at a time. The host adapter, escape removal, position reports and bit-length rules are shared by both implementations. [Vive parser](../../h264_nal.vive) · [Scalar release](https://github.com/vive-code-lang/vive/blob/56999925f08831f07655bcd2d8e1b23dc22f0f37/ports/ffmpeg/h264_nal.vive)

## Time per extraction and bit-length call

Each cell compares the packed parser with another implementation in the same block. Lower is faster. The 8,192-byte escaped input starts with 40 consecutive four-byte escape sequences and has a clean suffix. The two clean inputs contain no zero bytes. Allowing a borrow bypasses the copy when the NAL has no escapes.

| Raw NAL | Packed/scalar, forced copy | Packed/scalar, borrow allowed | Packed/stock, forced copy | Packed/stock, borrow allowed |
| --- | ---: | ---: | ---: | ---: |
| 24 bytes, clean | 0.850× | 0.794× | 1.202× | 1.471× |
| 8,192 bytes, clean | 0.626× | 0.557× | 0.983× | 0.947× |
| 8,192 bytes, 40 escapes | 0.680× | 0.652× | 0.633× | 0.605× |

The runs used Apple M5 Max and Clang 21.0.0. The scalar and packed archives were freshly exported with the same Core compiler from `32b6a250d8c5996a3837d730d3839003458331c3`. They linked the same FFmpeg C probe. The control used unmodified FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Each of the six execution orders ran four times for each input and padding mode. The ratio is the median of the 24 within-block ratios. The buffers were warm, the workspace was reused, and every result sum matched. The timing excludes application startup and video decoding. [All 432 observations and result sums](packed-pairs.json)

## Decoding and error checks

The patched FFmpeg executable decoded 67 frames with the same YUV bytes as stock. Three I_PCM frames also matched independently known pixels. The four generated streams exercise H.264 and HEVC in Annex B and length-prefixed MP4, with 16 frames per stream. All 12,160 direct cases matched stock. A forced refusal in the linked planner reached the real decoder. Denied skipped-position growth, overlapping or short caller views, and 20,000 sanitizer cases per implementation passed. These runs used a little-endian host. [Functional and sanitizer record](packed-functional.json) · [Fixture generation and checks](../../h264_nal_check.py)

The scalar source comes directly from Git revision `56999925f08831f07655bcd2d8e1b23dc22f0f37`, including its byte I/O helper. All four packed C exports from the clean compiler were compared byte for byte with the exports linked into the decoder. [Original scalar measurements](../../h264_nal_results.json)

## Reproduce

Run from a checkout containing the packed scanner, with the pinned FFmpeg archive available. The reference tree and the optional packed tree use separate build directories. Supply an FFmpeg with libx264 and libx265 for fixture generation. Use the Core `nativeC` from the measured compiler revision for the same compiler control.

```sh
python3 ports/ffmpeg/upstream/h264_nal_build.py --mode stock
python3 ports/ffmpeg/upstream/h264_nal_build.py --mode vive \
  --out .research-cache/ffmpeg/vive-h264-nal-packed --native-c /path/to/nativeC
python3 ports/ffmpeg/h264_nal_check.py \
  --vive .research-cache/ffmpeg/vive-h264-nal-packed/vive \
  --encoder /path/to/fixture-ffmpeg --sanitize --report /tmp/nal-functional.json
python3 ports/ffmpeg/h264_nal_compare.py --native-c /path/to/nativeC \
  --compiler-revision 32b6a250d8c5996a3837d730d3839003458331c3 \
  --report /tmp/nal-pairs.json
```

