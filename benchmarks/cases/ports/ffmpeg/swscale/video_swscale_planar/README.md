# Planar swscale bands

`planar_band` converts 192 pixels per call using limited-range BT.601. The runner reports ns per output pixel. Each arm writes to preallocated storage and checks its result against the same stock FFmpeg 8.1.1 bytes before timing. [Conversion entry](band.vive) · [Case definition](case.toml) · [Checks and timing boundary](../video_swscale_common/README.md)

| Selector | Geometry | Input → output | Arithmetic |
| --- | --- | --- | --- |
| `swscale-planar-yuv420-rgb0` (suite default) | 16 × 12 | 288 bytes YUV420P → 768 bytes RGB0 | Portable integer lookup |
| `swscale-planar-yuv420-rgb0-direct` | 96 × 2 | 288 bytes YUV420P → 768 bytes RGB0 | AArch64 fixed-point conversion on every host |
| `swscale-planar-bgr24-yuv420` | 16 × 12 | 576 bytes BGR24 → 288 bytes YUV420P | Averages each 2 × 2 group for chroma |

The two forward shapes interpret the same input bytes at different widths. In the direct shape both luma rows share a chroma row. The long rows exercise interleaved stores of R, G, B and 255 across multiple vector groups. Geometry and rounding both change between the forward shapes, so compare compiler revisions on the same selector to evaluate a change to the stores. [Lookup path](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/planar.vive) · [Direct path](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/direct_rgb.vive) · [Inverse path](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/planar_inverse.vive) · [Full-frame profiles](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/planar.md)

From the repository root, check all three shapes and time the direct conversion. The [suite guide](../../../../../README.md) lists the required toolchains.

```sh
./benchmarks/bench inputs ffmpeg
./benchmarks/bench check 'swscale-planar-*'
./benchmarks/bench run swscale-planar-yuv420-rgb0-direct
```

## Reproduce the direct capture

The direct output was captured on an Apple M5 Max. To reproduce it, run the following from this directory on AArch64 with stock FFmpeg 8.1.1 and NEON enabled. `cmp` exits successfully when all 768 bytes match. The ordinary benchmark reads the checked-in file on every host.

```sh
ffmpeg -v error -f rawvideo -pixel_format yuv420p -video_size 96x2 \
  -colorspace smpte170m -color_range tv -i yuv420-rgb0.input \
  -frames:v 1 -pix_fmt rgb0 -f rawvideo pipe:1 | cmp - yuv420-rgb0-direct.stock
```
