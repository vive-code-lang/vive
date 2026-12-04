# H.264/HEVC NAL framing

`h264_nal_plan` scans one network abstraction layer (NAL) unit and returns two byte counts in one word. The low 32 bits give the raw extent up to the next boundary. The high 32 bits give the length of the raw byte sequence payload (RBSP) after removing emulation-prevention bytes. The runner reports nanoseconds per NAL for the scan and the driver checksum. [Planner](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h264_nal.vive) · [Boundary scanner](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h26x/annexb.vive)

From the repository root, check all three inputs or time the escaped input in the default suite. [Suite setup and comparisons](../../../../../README.md)

```sh
./benchmarks/bench inputs ffmpeg
./benchmarks/bench check 'h264-nal-plan-*'
./benchmarks/bench run h264-nal-plan-escaped
```

| Selector | Input | Raw bytes consumed | RBSP bytes |
| --- | --- | ---: | ---: |
| `h264-nal-plan-short` | Clean bytes starting with header `67` (hex) | 24 | 24 |
| `h264-nal-plan-clean` | Clean bytes | 8,192 | 8,192 |
| `h264-nal-plan-escaped` | 40 repetitions of `00 00 03 00` followed by clean bytes | 8,192 | 8,152 |

Compare the two long inputs to isolate the extra work at escapes while holding the raw length fixed. The driver generates eight buffers for each shape, varies the clean bytes from 5 to 255 using the sample seed, checks both lengths, then cycles through the buffers. Four short checks exercise a start code, the behavior of `00 00 02` before and after an escape, and a literal `03` following an escape. [Selectors](case.toml) · [Fixtures and expected lengths](workload.cpp) · [Timing loop](../format_shared/corpus.hpp)

For changes to borrowing, copying, unescaping or bit-length calculation, use the registered FFmpeg extraction test. Its timer covers those operations together with the planner. [Extraction guide and original measurements](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h264_nal.md) · [FFmpeg test driver](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h264_nal_check.py)
