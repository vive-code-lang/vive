#include "h264_idct.h"

/* FFmpeg owns both live, disjoint allocations. The row-zero pointer can be
 * above the lowest-address row. Only an 8-bit little-endian decoder uses this
 * adapter; the checked kernel owns the transform, clipping and both writes. */
static void vive_idct(ViveH264IDCT *fn, uint8_t *dst, int16_t *block, int stride)
{
    const size_t pitch = stride < 0 ? -(int64_t)stride : stride;
    uint8_t *low = stride < 0 ? dst - 3 * pitch : dst;
    uint64_t written;
    av_assert0(fn(low, 3 * pitch + 4, (uint8_t *)block, 32,
                  (uint64_t)(int64_t)stride, &written));
}

static void vive_idct_add8(uint8_t *dst, int16_t *block, int stride)
{
    vive_idct(vive_h264_idct_add, dst, block, stride);
}

static void vive_idct_dc_add8(uint8_t *dst, int16_t *block, int stride)
{
    vive_idct(vive_h264_idct_dc_add, dst, block, stride);
}
