# BGR24 to planar YUV420

The provider replaces FFmpeg's portable, AArch64 NEON and 32-bit x86 MMXEXT callbacks. The portable kernel averages four BGR samples before chroma conversion. NEON converts a 16-pixel strip on two rows before running the portable right edge. MMXEXT uses a saturating four-coefficient transform on interior row pairs. [Portable and NEON](ordered.vive) · [MMXEXT](mmx.vive)

The portable callback loads signed 32-bit coefficients. NEON and MMXEXT read their own packed tables. Overlapping input, output and coefficient storage share one logical address space, so a store becomes visible to subsequent loads. If allocation fails, the same checked schedule reads and writes the native ranges directly. [Native binding](swscale_rgb_yuv_adapter.h) · [Shared ranges](../../avutil/shared_rows.h)

For an odd-height NEON strip, the binding uses every component of the next row supplied by the AVFrame. It fills missing components of a partially supplied row with zero and limits extra luma stores to the output allocation. When a raw caller supplies none of the next row, the conversion repeats the last input row.

FFmpeg 8.1.1's AArch64 big-endian assembly reads the source stride from the unused half of its stack argument. Vive uses the declared signed stride. In QEMU, the original instructions matched all 2,880 checked allocations when the control supplied that stride at the offset the assembly reads. An ordinary unmodified call reproduced a different second row.

Run the public-layout and ordered-access comparisons with two configured builds.

```sh
python3 ports/ffmpeg/swscale/rgb_yuv_callbacks/check.py --stock STOCK --vive VIVE --link LINK
python3 ports/ffmpeg/swscale/rgb_yuv_callbacks/ordered_check.py --stock STOCK --vive VIVE --link LINK
```
