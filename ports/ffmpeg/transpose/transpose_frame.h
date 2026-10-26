/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TRANSPOSE_FRAME_H
#define VIVE_TRANSPOSE_FRAME_H
#include <stdatomic.h>
#include "libavutil/common.h"
#include "libavutil/frame.h"
#include "libavutil/error.h"
#include "transpose_api.h"

struct ViveTransposeView { uint8_t *base; size_t length; uint64_t pitch; int negative; };

/* Prove the exact borrowed interval belongs to a live AVBufferRef before
   forming its pointer. Negative linesizes start from the logical last row. */
static int vive_transpose_view(const AVFrame *frame, int plane, unsigned first,
                               unsigned rows, uint64_t row_bytes, struct ViveTransposeView *view)
{
    const AVBufferRef *owner = av_frame_get_plane_buffer(frame, plane);
    if (!owner || !rows || !row_bytes) return AVERROR_INVALIDDATA;
    const int64_t stride = frame->linesize[plane];
    const uint64_t pitch = stride < 0 ? (uint64_t)-stride : (uint64_t)stride;
    const uintptr_t ptr = (uintptr_t)frame->data[plane], base = (uintptr_t)owner->data;
    if (ptr < base || ptr-base > owner->size || row_bytes > pitch) return AVERROR_INVALIDDATA;
    uint64_t offset = ptr-base;
    const uint64_t lowest = stride < 0 ? (uint64_t)first+rows-1 : first;
    const uint64_t distance = lowest*pitch;
    if (stride < 0) {
        if (distance > offset) return AVERROR_INVALIDDATA;
        offset -= distance;
    } else {
        if (distance > owner->size-offset) return AVERROR_INVALIDDATA;
        offset += distance;
    }
    const uint64_t length = (uint64_t)(rows-1)*pitch+row_bytes;
    if (length > owner->size-offset) return AVERROR_INVALIDDATA;
    *view = (struct ViveTransposeView){owner->data+(size_t)offset, (size_t)length, pitch, stride < 0};
    return 0;
}

struct ViveTransposePlane {
    struct ViveTransposeView src, dst;
    unsigned width, height, unit;
};

static bool vive_transpose_overlap(const struct ViveTransposeView *a, const struct ViveTransposeView *b)
{
    uintptr_t x=(uintptr_t)a->base, y=(uintptr_t)b->base;
    return x <= y ? y-x < a->length : x-y < b->length;
}

/* Validate all descriptors and mutable-plane disjointness before the first
   worker is launched, including when an allocator packs planes into one ref. */
static int vive_transpose_prepare(struct ViveTransposePlane *planes, int count,
                                  const AVFrame *in, AVFrame *out, int hsub, int vsub, const int *units)
{
    for (int i=0; i<count; i++) {
        struct ViveTransposePlane *p=&planes[i];
        p->width=AV_CEIL_RSHIFT(in->width, i==1 || i==2 ? hsub : 0);
        p->height=AV_CEIL_RSHIFT(in->height, i==1 || i==2 ? vsub : 0);
        p->unit=units[i];
        if (vive_transpose_view(in,i,0,p->height,(uint64_t)p->width*p->unit,&p->src)<0 ||
            vive_transpose_view(out,i,0,p->width,(uint64_t)p->height*p->unit,&p->dst)<0)
            return AVERROR_INVALIDDATA;
    }
    for (int i=0; i<count; i++) for (int j=0; j<count; j++)
        if (vive_transpose_overlap(&planes[i].dst,&planes[j].src) ||
            (i<j && vive_transpose_overlap(&planes[i].dst,&planes[j].dst)))
            return AVERROR_INVALIDDATA;
    return 0;
}

/* One call per nonempty slice. Its mutable view excludes every other job's
   rows and each row's trailing padding after the last active pixel. */
static int vive_transpose_plane(const struct ViveTransposePlane *p, unsigned first, unsigned end, int dir)
{
    if (first==end) return 0;
    if (first>end || end>p->width) return AVERROR_INVALIDDATA;
    uint64_t row=p->dst.negative ? p->width-end : first;
    uint64_t offset=row*p->dst.pitch;
    uint64_t length=(uint64_t)(end-first-1)*p->dst.pitch+(uint64_t)p->height*p->unit;
    uint64_t written;
    bool ok=vive_transpose_slice(p->src.base,p->src.length,p->dst.base+(size_t)offset,(size_t)length,
                                 p->width,p->height,first,end,p->unit,p->src.pitch,p->dst.pitch,
                                 p->src.negative,p->dst.negative,dir,&written);
    return ok && written==(uint64_t)(end-first)*p->height*p->unit ? 0 : AVERROR_INVALIDDATA;
}
#endif
