/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_ME_COMPARE_LOCAL
#include VIVE_MPV_ME_COMPARE_LOCAL
#else
#include "vive_mpv_me_compare.h"
#endif

typedef struct ViveMECompare {
    MPVEncContext *s;
    int src, ref;
    me_cmp_func luma, chroma;
} ViveMECompare;

static uint8_t *me_plane_temp(MotionEstContext *c, unsigned plane)
{
    return plane ? c->temp + 16*c->stride + 8*(plane-1) : c->temp;
}

bool ff_vive_me_blit(uint64_t handle, uint64_t quarter, uint64_t avg, uint64_t table, uint64_t phase,
                     uint64_t plane, uint64_t backward, uint64_t x, uint64_t y,
                     uint64_t dx, uint64_t dy, uint64_t height)
{
    ViveMECompare *job = (ViveMECompare *)(uintptr_t)handle;
    MotionEstContext *c = &job->s->me;
    ptrdiff_t stride = plane ? c->uvstride : c->stride;
    const uint8_t *src = c->ref[job->ref + 2*backward][plane] + (int32_t)x + (int32_t)y*stride;
    uint8_t *dst = me_plane_temp(c,plane) + dx + dy*stride;
    if (quarter)
        (avg ? c->qpel_avg : c->qpel_put)[table][phase](dst,src,stride);
    else
        (avg ? c->hpel_avg : c->hpel_put)[table][phase](dst,src,stride,height);
    return true;
}

bool ff_vive_me_pixels(uint64_t handle, uint64_t plane, uint64_t interpolated,
                       uint64_t x, uint64_t y, uint64_t height, uint64_t *score)
{
    ViveMECompare *job = (ViveMECompare *)(uintptr_t)handle;
    MotionEstContext *c = &job->s->me;
    me_cmp_func metric = plane ? job->chroma : job->luma;
    ptrdiff_t stride = plane ? c->uvstride : c->stride;
    const uint8_t *src = c->src[job->src][plane];
    if (interpolated)
        *score = metric(job->s,me_plane_temp(c,plane),src,stride,height);
    else
        *score = metric(job->s,src,c->ref[job->ref][plane]+(int32_t)x+(int32_t)y*stride,stride,height);
    return true;
}

bool ff_vive_me_basis(uint64_t handle, uint64_t block, uint64_t *fx, uint64_t *fy,
                      uint64_t *cx, uint64_t *cy)
{
    MotionEstContext *c = &((ViveMECompare *)(uintptr_t)handle)->s->me;
    *fx = c->direct_basis_mv[block][0]; *fy = c->direct_basis_mv[block][1];
    *cx = c->co_located_mv[block][0]; *cy = c->co_located_mv[block][1];
    return true;
}

static int get_flags(MotionEstContext *c, int direct, int chroma)
{
    uint64_t flags;
    av_assert0(vive_mpv_me_flags(c->avctx->flags & AV_CODEC_FLAG_QPEL,direct,chroma,&flags));
    return flags;
}

static int cmp_inline(MPVEncContext *s, int x, int y, int dx, int dy, int size, int h,
                      int ref, int src, me_cmp_func luma, me_cmp_func chroma_metric,
                      int quarter, int chroma)
{
    ViveMECompare job = {s,src,ref,luma,chroma_metric};
    uint64_t score;
    av_assert0(vive_mpv_me_compare((uintptr_t)&job,x,y,dx,dy,size,h,quarter,chroma,&score));
    return (int32_t)score;
}

static int cmp_direct_inline(MPVEncContext *s, int x, int y, int dx, int dy, int size, int h,
                             int ref, int src, me_cmp_func luma, me_cmp_func chroma, int quarter)
{
    MotionEstContext *c = &s->me;
    ViveMECompare job = {s,src,ref,luma,chroma};
    uint64_t score;
    av_assert0(vive_mpv_me_direct((uintptr_t)&job,x,y,dx,dy,quarter,s->c.mv_type == MV_TYPE_8X8,
                                  c->xmin,c->xmax,c->ymin,c->ymax,s->c.pp_time,s->c.pb_time,&score));
    return (int32_t)score;
}
