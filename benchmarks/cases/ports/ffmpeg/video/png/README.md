# PNG scanline reconstruction

Each call to `png_unfilter` rebuilds one 512-pixel RGBA8 row from its residual bytes and the decoded row above it. The runner reports ns per reconstructed byte, with 2,048 bytes per call. The clock includes argument checks, reconstruction, checking the returned length and sampling a byte for the checksum. The driver prepares all buffers and residuals before timing. [Case definition](case.toml) · [Row procedure](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/png.vive) · [Driver](workload.cpp)

The [public caller](row.vive) supplies the filter and bytes per pixel by value. The worker can edit those local copies. The C++ driver receives the reconstructed bytes and the number written.

| Selector | Predictor | Timed rows |
| --- | --- | --- |
| `png-paeth` (suite default) | Chooses the left, upper or upper-left byte closest to the prediction `left + up − upper_left`. The next pixel depends on the previous reconstructed pixel in the same channel. | 76 |
| `png-up` | Adds each residual to the byte above it, modulo 256. The byte additions are independent. | 77 |

From the repository root, check both filters and time Paeth. See the [suite guide](../../../../../README.md) for toolchains and revision comparisons.

```sh
./benchmarks/bench inputs ffmpeg
./benchmarks/bench check png-up png-paeth
./benchmarks/bench run png-paeth
```

## How the driver checks a row

The driver draws a 512 × 384 image of four colors in 48 × 9 tiles. It encodes the five PNG filters in rotation (`y % 5`), decodes all 384 rows in order and compares every byte with the original image. A timed batch cycles through rows of its selected filter from a seeded starting point. The C++ and Rust controls process independent color channels together for Paeth on four- and eight-byte pixels. [C++ control](baseline.cpp) · [Rust control](baseline.rs)

Separate checks cover the first row, partial pixels, all five filters, pixel widths of 1, 2, 3, 4, 6 and 8 bytes, Paeth ties, and aliased read-only inputs. Invalid calls must preserve the caller’s buffers and length slot. [Row checks](workload.cpp) · [Port checks](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/png_check.py)

The original packed profile also measured stock FFmpeg on a noisy image with architecture-specific dispatch. Use that study for decoder context. This row clock excludes packet handling, zlib and Adam7 passes. [Original generator](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/upstream/png_timing.py) · [Packed profile](https://github.com/vive-code-lang/vive/blob/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/ports/ffmpeg/results/png/packed/README.md) · [Per-filter medians](https://github.com/vive-code-lang/vive/blob/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/ports/ffmpeg/results/png/packed/rows/summary.tsv) · [Dispatch and row counts](https://github.com/vive-code-lang/vive/blob/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/ports/ffmpeg/results/png/packed/rows/controls.json)
