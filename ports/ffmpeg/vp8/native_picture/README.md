# VP8 picture decoding

The registered FFmpeg VP8 decoder keeps five physical frame buffers. Four roles name its current, previous, golden and alternate pictures. Surface chooses the stale buffers it can release, the next free buffer, the entropy bank and the roles for the next picture. Each frame worker rebases these roles into its own storage. The FFmpeg adapter retains the actual AVFrame references and owns allocation and release. [Frame slots](slots.vive) · [Shared reference operations](../reference.vive)

A single worker or frame-threaded decoder uses a sliding macroblock row with saved top modes. Slice workers share a padded full-picture grid. Surface computes the allocation sizes, signed row offsets, coefficient partition and neighboring workers from that layout. [Picture geometry](geometry.vive) · [Row workers](workers.vive)

Surface also selects intra predictors, synthesizes missing boundary samples, restores the previous macroblock border, applies residual coefficients and filters reconstructed pixels. The original VP7 registration continues to select its own predictors and kernels. [Intra prediction](intra.vive) · [Saved borders](border.vive) · [Filter and inverse DCT](filter.vive)

With matching stock and Vive FFmpeg 8.1.1 builds, compare the pixels produced by the single-worker, slice-threaded and frame-threaded decoders. FFmpeg’s FATE resize stream exercises repeated changes to the physical grid and saved roles.

```sh
python3 ports/ffmpeg/vp8/native_picture/check.py \
  --stock "$STOCK_BUILD" --candidate "$VIVE_BUILD" \
  --input "$FATE_SAMPLES/vp8/frame_size_change.webm"
```
