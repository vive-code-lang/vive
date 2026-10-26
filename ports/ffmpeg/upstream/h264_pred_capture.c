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
ViveH264Add vive_traced_h264_pred_add;
bool vive_h264_pred_add(uint8_t *p,size_t n,uint8_t *b,size_t nb,uint8_t *scratch,size_t ns,
                        uint64_t origin,uint64_t stride,uint64_t depth,uint64_t side,uint64_t mode,
                        uint64_t filtered,uint64_t tl,uint64_t tr,uint64_t *out)
{
    if (!vive_traced_h264_pred_add(p,n,b,nb,scratch,ns,origin,stride,depth,side,mode,filtered,tl,tr,out) ||
        *out!=side*side)
        abort();
    record(depth,filtered?80:64+side,mode);
    return true;
}

ViveH264AddGroup vive_traced_h264_pred_add_group;
bool vive_h264_pred_add_group(uint8_t *p,size_t n,uint8_t *b,size_t nb,const uint8_t *offsets,size_t no,
                              uint64_t origin,uint64_t stride,uint64_t depth,uint64_t count,
                              uint64_t mode,uint64_t *out)
{
    if (!vive_traced_h264_pred_add_group(p,n,b,nb,offsets,no,origin,stride,depth,count,mode,out) ||
        *out!=count*16)
        abort();
    record(depth,96+count,mode);
    return true;
}
