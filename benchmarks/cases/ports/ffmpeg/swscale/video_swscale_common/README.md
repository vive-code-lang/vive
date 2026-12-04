# FFmpeg swscale bands

`band.hpp` drives the three planar conversion cases. The case manifest stages one `.input` and one `.stock` file under each shape’s name. The driver reads them before timing, calls the selected implementation with caller-owned storage, and compares its output with the stock FFmpeg 8.1.1 capture. [Band driver](band.hpp) · [Fixture mapping](../video_swscale_planar/case.toml) · [Selectors and commands](../video_swscale_planar/README.md)

## What a successful check establishes

- With eight extra destination bytes, the conversion returns the captured length, matches every active byte and preserves the guard bytes.
- A source or destination one byte short, an invalid conversion mode or a null length slot causes refusal. The driver checks that the destination and length sentinel survive those calls.
- Overlapping source and destination views cause refusal with the original bytes and length sentinel intact.

During timing the driver passes the exact destination capacity, reuses both buffers and adds the return status, length and one sampled output byte to the checksum. Each conversion produces 192 pixels. [Native timing loop](../../../../../native/bench.hpp)

## Trace the stock capture

The original linked replay compared stock conversions using reused and fresh contexts with the Vive conversion through a C `AVFrame` caller. Its `planar` mode checks the 16 × 12 input and output files against the linked FFmpeg build. The replay script and its setup live in the frozen checkout. The 96 × 2 direct conversion has a separate capture recipe in the case guide. [Frozen replay](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/swscale/video_swscale_common/replay.py) · [Full-frame caller](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/planar_frame.c) · [Direct capture](../video_swscale_planar/README.md#reproduce-the-direct-capture)
