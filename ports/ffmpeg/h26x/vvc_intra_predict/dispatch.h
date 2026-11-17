/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_intra_predict.h"
#include "vvc_intra_predict/plane_span.h"

typedef struct VVCIntraPrediction VVCIntraPrediction;
struct VVCIntraPrediction {
    const VVCLocalContext *lc;
    int depth, unit;
    ptrdiff_t stride;
    uint8_t *dst;
    IntraEdgeParams edge;
    void (*prepare)(VVCIntraPrediction *, int, int, int, int, int, int, int, int, int);
};

static av_always_inline VVCIntraPrediction *intra_prediction(uint64_t handle)
{
    return (VVCIntraPrediction *)(uintptr_t)handle;
}

bool ff_vive_vip_mip_info(uint64_t handle, uint64_t x, uint64_t y, uint64_t *info)
{
    const VVCFrameContext *fc = intra_prediction(handle)->lc->fc;
    *info = fc->tab.imf[y * fc->ps.pps->min_cb_width + x];
    return true;
}

bool ff_vive_vip_prepare(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t c,
                         uint64_t mip, uint64_t mode, uint64_t ref, uint64_t pdpc)
{
    VVCIntraPrediction *p = intra_prediction(handle);
    const AVFrame *frame = p->lc->fc->frame;
    const ptrdiff_t pitch = frame->linesize[c];
    p->stride = pitch / p->unit;
    p->dst = frame->data[c] + (ptrdiff_t)y * pitch + x * p->unit;
    p->prepare(p, x, y, w, h, c, mip, (int)(int64_t)mode, ref, pdpc);
    return true;
}

bool ff_vive_vip_mip(uint64_t handle, uint64_t w, uint64_t h, uint64_t mode, uint64_t transpose)
{
    VVCIntraPrediction *p = intra_prediction(handle);
    p->lc->fc->vvcdsp.intra.pred_mip(p->dst, p->edge.top, p->edge.left, w, h, p->stride, mode, transpose);
    return true;
}

#define VVC_INTRA_EDGES(name)                                                    \
bool ff_vive_vip_##name(uint64_t handle, uint64_t w, uint64_t h)                 \
{                                                                                \
    VVCIntraPrediction *p = intra_prediction(handle);                            \
    p->lc->fc->vvcdsp.intra.pred_##name(p->dst, p->edge.top, p->edge.left,       \
                                        w, h, p->stride);                        \
    return true;                                                                 \
}
VVC_INTRA_EDGES(planar)
VVC_INTRA_EDGES(dc)
#undef VVC_INTRA_EDGES

bool ff_vive_vip_vert(uint64_t handle, uint64_t w, uint64_t h)
{
    VVCIntraPrediction *p = intra_prediction(handle);
    p->lc->fc->vvcdsp.intra.pred_v(p->dst, p->edge.top, w, h, p->stride);
    return true;
}
bool ff_vive_vip_horz(uint64_t handle, uint64_t w, uint64_t h)
{
    VVCIntraPrediction *p = intra_prediction(handle);
    p->lc->fc->vvcdsp.intra.pred_h(p->dst, p->edge.left, w, h, p->stride);
    return true;
}

#define VVC_INTRA_ANGULAR(axis)                                                  \
bool ff_vive_vip_angular_##axis(uint64_t handle, uint64_t w, uint64_t h,          \
                               uint64_t c, uint64_t mode, uint64_t ref,          \
                               uint64_t pdpc)                                    \
{                                                                                \
    VVCIntraPrediction *p = intra_prediction(handle);                            \
    p->lc->fc->vvcdsp.intra.pred_angular_##axis(p->dst, p->edge.top, p->edge.left,\
        w, h, p->stride, c, (int)(int64_t)mode, ref, p->edge.filter_flag, pdpc); \
    return true;                                                                 \
}
VVC_INTRA_ANGULAR(v)
VVC_INTRA_ANGULAR(h)
#undef VVC_INTRA_ANGULAR

bool ff_vive_vip_combine(uint64_t handle, uint64_t w, uint64_t h, uint64_t mode)
{
    VVCIntraPrediction *p = intra_prediction(handle);
    ptrdiff_t pitch = p->stride * p->unit;
    VivePlaneSpan span = vive_plane_span(h, pitch, w * p->unit);
    return vive_vvc_intra_combine(p->dst + span.low, span.len, p->edge.left - p->unit, (h + 1) * p->unit,
               p->edge.top - p->unit, (w + 1) * p->unit, w, h, p->stride,
               -span.low / p->unit, p->depth, HAVE_BIGENDIAN, mode);
}
