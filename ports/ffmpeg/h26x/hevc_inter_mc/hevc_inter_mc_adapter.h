/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_INTER_MC_LOCAL
#include VIVE_HEVC_INTER_MC_LOCAL
#else
#include "hevc_inter_mc.h"
#endif

typedef struct FFViveMCRef {
    const uint8_t *data;
    ptrdiff_t stride;
    const Mv *mv;
    int current;
} FFViveMCRef;

typedef struct FFViveMCBlock {
    HEVCLocalContext *lc;
    FFViveMCRef ref[2];
    uint8_t *dst;
    ptrdiff_t stride;
    int w, h, plane, shift;
    int weight, offset;
    const MvField *field;
} FFViveMCBlock;

bool ff_vive_mc_block_vector(uint64_t handle, uint64_t i, uint64_t *x, uint64_t *y, uint64_t *current)
{
    const FFViveMCBlock *b = (const FFViveMCBlock *)(uintptr_t)handle;
    *x = b->ref[i].mv->x;
    *y = b->ref[i].mv->y;
    *current = b->ref[i].current;
    return true;
}

bool ff_vive_mc_block_direct(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[i];
    r->data += (ptrdiff_t)y * r->stride + (ptrdiff_t)(x << b->shift);
    return true;
}

bool ff_vive_mc_block_extend(uint64_t handle, uint64_t i, uint64_t x, uint64_t y,
                          uint64_t w, uint64_t h, uint64_t width, uint64_t height, uint64_t before)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[i];
    uint8_t *edge = i ? b->lc->edge_emu_buffer2 : b->lc->edge_emu_buffer;
    const ptrdiff_t delta = (ptrdiff_t)(height - 1) * r->stride;
    const ptrdiff_t low = FFMIN(0, delta);
    const size_t span = FFABS(delta) + (width << b->shift);
    const ptrdiff_t pitch = EDGE_EMU_BUFFER_STRIDE << b->shift;
    if (!vive_hevc_inter_edge(r->data + low, span, edge, sizeof(b->lc->edge_emu_buffer),
                              -low, r->stride, pitch, x, y, w, h, width, height, b->shift))
        return false;
    r->data = edge + before * (pitch + (1 << b->shift));
    r->stride = pitch;
    return true;
}

/* The DSP table supplies the installed interpolation kernels. Surface selects
 * the reference, width, fractional axes and weighted form. */
#define FF_VIVE_INTER_DSP(b, name, i, x, y)                                     \
    (((b)->plane ? (b)->lc->parent->hevcdsp.put_hevc_epel##name                  \
                 : (b)->lc->parent->hevcdsp.put_hevc_qpel##name)[i][!!(y)][!!(x)])

bool ff_vive_mc_block_first(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[0];
    FF_VIVE_INTER_DSP(b,,i,x,y)(b->lc->tmp, r->data, r->stride, b->h, x, y, b->w);
    return true;
}

bool ff_vive_mc_block_uni(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[0];
    FF_VIVE_INTER_DSP(b,_uni,i,x,y)(b->dst, b->stride, r->data, r->stride, b->h, x, y, b->w);
    return true;
}

bool ff_vive_mc_block_uni_w(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[0];
    const SliceHeader *sh = &b->lc->parent->sh;
    int denom = b->plane ? sh->chroma_log2_weight_denom : sh->luma_log2_weight_denom;
    FF_VIVE_INTER_DSP(b,_uni_w,i,x,y)(b->dst, b->stride, r->data, r->stride, b->h,
                                       denom, b->weight, b->offset, x, y, b->w);
    return true;
}

bool ff_vive_mc_block_bi(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    FFViveMCRef *r = &b->ref[1];
    FF_VIVE_INTER_DSP(b,_bi,i,x,y)(b->dst, b->stride, r->data, r->stride,
                                    b->lc->tmp, b->h, x, y, b->w);
    return true;
}

bool ff_vive_mc_block_bi_w(uint64_t handle, uint64_t i, uint64_t x, uint64_t y)
{
    FFViveMCBlock *b = (FFViveMCBlock *)(uintptr_t)handle;
    const FFViveMCRef *r = &b->ref[1];
    const SliceHeader *sh = &b->lc->parent->sh;
    int p = b->plane - 1, a = b->field->ref_idx[0], z = b->field->ref_idx[1];
    int denom = b->plane ? sh->chroma_log2_weight_denom : sh->luma_log2_weight_denom;
    int w0 = b->plane ? sh->chroma_weight_l0[a][p] : sh->luma_weight_l0[a];
    int w1 = b->plane ? sh->chroma_weight_l1[z][p] : sh->luma_weight_l1[z];
    int o0 = b->plane ? sh->chroma_offset_l0[a][p] : sh->luma_offset_l0[a];
    int o1 = b->plane ? sh->chroma_offset_l1[z][p] : sh->luma_offset_l1[z];
    FF_VIVE_INTER_DSP(b,_bi_w,i,x,y)(b->dst, b->stride, r->data, r->stride, b->lc->tmp,
                                      b->h, denom, w0, w1, o0, o1, x, y, b->w);
    return true;
}
#undef FF_VIVE_INTER_DSP

static void ff_vive_mc_block_run(FFViveMCBlock *b, const HEVCPPS *pps, const HEVCSPS *sps,
                              int x, int y, int multiple)
{
    b->shift = sps->pixel_shift;
    av_assert0(vive_hevc_inter_block((uintptr_t)b, x, y, b->w, b->h, sps->width, sps->height,
               !!b->plane, b->plane ? sps->hshift[1] : 0, b->plane ? sps->vshift[1] : 0,
               b->lc->parent->sh.slice_type,
               pps->weighted_pred_flag, pps->weighted_bipred_flag, multiple));
}

static void luma_mc_uni(HEVCLocalContext *lc, const HEVCPPS *pps, const HEVCSPS *sps,
                        uint8_t *dst, ptrdiff_t stride, const AVFrame *src, const Mv *mv,
                        int x, int y, int w, int h, int weight, int offset)
{
    FFViveMCBlock b = { .lc = lc, .dst = dst, .stride = stride, .w = w, .h = h,
                        .weight = weight, .offset = offset,
                        .ref = {{src->data[0], src->linesize[0], mv, src == lc->parent->cur_frame->f}} };
    ff_vive_mc_block_run(&b, pps, sps, x, y, 0);
}

static void luma_mc_bi(HEVCLocalContext *lc, const HEVCPPS *pps, const HEVCSPS *sps,
                       uint8_t *dst, ptrdiff_t stride, const AVFrame *a, const Mv *ma,
                       int x, int y, int w, int h, const AVFrame *z, const Mv *mz, MvField *field)
{
    FFViveMCBlock b = { .lc = lc, .dst = dst, .stride = stride, .w = w, .h = h, .field = field,
                        .ref = {{a->data[0], a->linesize[0], ma}, {z->data[0], z->linesize[0], mz}} };
    ff_vive_mc_block_run(&b, pps, sps, x, y, 1);
}

static void chroma_mc_uni(HEVCLocalContext *lc, const HEVCPPS *pps, const HEVCSPS *sps,
                          uint8_t *dst, ptrdiff_t stride, const uint8_t *src, ptrdiff_t srcstride,
                          int list, int x, int y, int w, int h, const MvField *field,
                          int weight, int offset)
{
    const AVFrame *cur = lc->parent->cur_frame->f;
    FFViveMCBlock b = { .lc = lc, .dst = dst, .stride = stride, .w = w, .h = h, .plane = 1,
                        .weight = weight, .offset = offset,
                        .ref = {{src, srcstride, &field->mv[list], src == cur->data[1] || src == cur->data[2]}} };
    ff_vive_mc_block_run(&b, pps, sps, x, y, 0);
}

static void ff_vive_chroma_mc_bi(HEVCLocalContext *lc, const HEVCPPS *pps, const HEVCSPS *sps,
                         uint8_t *dst, ptrdiff_t stride, const AVFrame *a, const AVFrame *z,
                         int x, int y, int w, int h, const MvField *field, int cidx)
{
    int p = cidx + 1;
    FFViveMCBlock b = { .lc = lc, .dst = dst, .stride = lc->parent->cur_frame->f->linesize[p],
                        .w = w, .h = h, .plane = p, .field = field,
                        .ref = {{a->data[p], a->linesize[p], &field->mv[0]},
                                {z->data[p], z->linesize[p], &field->mv[1]}} };
    ff_vive_mc_block_run(&b, pps, sps, x, y, 1);
}
