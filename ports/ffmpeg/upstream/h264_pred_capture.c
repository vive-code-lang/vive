/* Test-only wrapper around the checked producer in a private FFmpeg relink. */
#include "h264_pred.h"
#include <stdio.h>
#include <stdlib.h>
ViveH264Pred vive_traced_h264_pred_square;

ViveH264Direction vive_traced_h264_pred_direction4;

static void record(uint64_t depth, uint64_t side, uint64_t mode)
{
    static FILE *file;
    uint8_t event[] = {depth, side, mode};
    if (!file)
        file = fopen(getenv("VIVE_H264_PRED_TRACE"), "wb");
    if (!file || fwrite(event, sizeof(event), 1, file) != 1)
        abort();
}

bool vive_h264_pred_square(uint8_t *p, size_t n, uint64_t origin, uint64_t stride,
                           uint64_t depth, uint64_t side, uint64_t mode, uint64_t *out)
{
    if (!vive_traced_h264_pred_square(p, n, origin, stride, depth, side, mode, out) ||
        *out != side * side)
        abort();
    record(depth, side, mode);
    return true;
}

bool vive_h264_pred_direction4(uint8_t *p, size_t n, uint64_t origin, uint64_t stride,
                               uint64_t depth, uint64_t mode, uint64_t right, uint64_t *out)
{
    if (!vive_traced_h264_pred_direction4(p, n, origin, stride, depth, mode, right, out) || *out != 16)
        abort();
    record(depth, 4, mode);
    return true;
}

ViveH264Pred vive_traced_h264_pred_chroma;
bool vive_h264_pred_chroma(uint8_t *p, size_t n, uint64_t origin, uint64_t stride,
                           uint64_t depth, uint64_t height, uint64_t mode, uint64_t *out)
{
    if (!vive_traced_h264_pred_chroma(p, n, origin, stride, depth, height, mode, out) || *out != 8 * height)
        abort();
    record(depth, 32 + height, mode);
    return true;
}

ViveH264Luma8 vive_traced_h264_pred_luma8;
bool vive_h264_pred_luma8(uint8_t *p, size_t n, uint8_t *scratch, size_t capacity,
                          uint64_t origin, uint64_t stride, uint64_t depth, uint64_t mode,
                          uint64_t tl, uint64_t tr, uint64_t *out)
{
    if (!vive_traced_h264_pred_luma8(p, n, scratch, capacity, origin, stride, depth, mode, tl, tr, out) ||
        *out != 64)
        abort();
    record(depth, 8, mode);
    return true;
}
