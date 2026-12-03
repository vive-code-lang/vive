# Padded RGBA transpose

`ffmpeg-transpose-rgba-padded` measures the cost of turning source columns into destination rows. Each call transposes one 192 × 128 RGBA image into a tightly packed 128 × 192 image. The input has 16 padding pixels per row, so adjacent pixels in a source column are 832 bytes apart. The runner reports ns per visible pixel, with 24,576 pixels per call. [Case definition](case.toml) · [Vive procedure](rgba.vive)

Run from the repository root after setting up the [benchmark toolchain](../../../../../README.md).

```sh
./benchmarks/bench check ffmpeg-transpose-rgba-padded
./benchmarks/bench run ffmpeg-transpose-rgba-padded
```

## What the traversal preserves

The Vive source visits destination pixels in order. Its four-byte copy moves `src[y * 832 + x * 4]` to `dst[x * 512 + y * 4]`. The C++ and Rust controls tile complete images in 8 × 8 blocks. On a short view they visit pixels in destination order to preserve the same partial output. [C++ control](baseline.cpp) · [Rust control](baseline.rs)

The driver first exposes `3 * 832 + 3` input bytes, leaving the fourth pixel of the first source column one byte short. Each arm must signal failure after writing exactly the first three pixels and preserve the rest of the destination. With the complete input, the driver checks every channel against its source coordinate and both destination guards. [Driver](workload.cpp)

Timing reuses the seeded source and destination, about 200 KiB in total. Each iteration checks success and samples one output byte. The original 1280 × 720 study uses the same padding rule and examines hand-written tiles in the FFmpeg port. Its filter graph and frame allocation are outside this case’s clock. [Source and pitch study](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/transpose/experiments/tiles/README.md)
