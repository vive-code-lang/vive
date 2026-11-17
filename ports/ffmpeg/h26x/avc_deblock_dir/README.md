# H.264 directional deblocking

The macroblock scheduler calls `filter_mb_dir` once per direction. [direction.vive](direction.vive) uses the current and neighboring block types, residual counts and motion vectors to determine four boundary strengths per edge. For B pictures it compares both reference-list orderings. For MBAFF it can split a frame macroblock's top boundary into two independently quantized field boundaries. The same planner produces the spatial offsets for full-resolution luma, 4:4:4 chroma and subsampled chroma.

The FFmpeg adapter lends the original residual, reference and motion-vector caches, looks up the selected neighbor's picture data and invokes the existing threshold and pixel callbacks in sequence. The combined build enables `--enable-libvive-avc-deblock-dir`. [Registered entry point](ffmpeg.patch)

Set `FFMPEG_STOCK_BUILD` to a configured and built FFmpeg 8.1.1 tree with H.264 enabled. From the repository root run

```sh
D=/tmp/vive-avc-dir
H="$PWD/ports/ffmpeg/h26x"
mkdir -p "$D"
PYTHONPATH=ports/ffmpeg python3 -m h26x.avc_deblock_dir.build "$D/link" --core "$PWD/core" --no-local-exports
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H/service_check.mk" \
  CHECK_SOURCE="$H/avc_deblock_dir/check.c" CHECK_LIB="$D/link/libvive_avc_deblock_dir.a" \
  CHECK_OUT="$D/check" "$D/check"
"$D/check"
```

The differential records the ordered decoder DSP calls made by the pinned FFmpeg planner and by the Surface planner. It compares the plane address, stride, selected kernel, alpha, beta and each clipping value across progressive, field and MBAFF blocks, reordered reference pictures, coefficient-cache sources and chroma formats.
