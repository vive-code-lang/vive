/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_DEBLOCK_DIR_LOCAL
#include VIVE_AVC_DEBLOCK_DIR_LOCAL
#else
#include "vive_avc_deblock_dir.h"
#endif

typedef struct AVCDeblockDirection {
    const H264Context *h;
    uint8_t *plane[3];
    unsigned int stride[2];
    int x, y, a, b;
} AVCDeblockDirection;

static inline AVCDeblockDirection *avc_dir(uint64_t ctx)
{
    return (AVCDeblockDirection *)(uintptr_t)ctx;
}

bool ff_vive_avc_dir_mb_kind(uint64_t ctx, uint64_t mb, uint64_t *kind)
{
    *kind = avc_dir(ctx)->h->cur_pic.mb_type[mb];
    return true;
}

bool ff_vive_avc_dir_neighbor_coeff(uint64_t ctx, uint64_t mb, uint64_t coded, uint64_t *bits)
{
    const H264Context *h = avc_dir(ctx)->h;
    *bits = coded ? h->cbp_table[mb] : AV_RL32(&h->non_zero_count[mb][12]);
    return true;
}

bool ff_vive_avc_dir_neighbor_qp(uint64_t ctx, uint64_t mb, uint64_t *y, uint64_t *cb, uint64_t *cr)
{
    const H264Context *h = avc_dir(ctx)->h;
    const int qp = h->cur_pic.qscale_table[mb];
    *y = qp;
    *cb = get_chroma_qp(h->ps.pps, 0, qp);
    *cr = get_chroma_qp(h->ps.pps, 1, qp);
    return true;
}

bool ff_vive_avc_dir_apply(uint64_t ctx, uint64_t plane, uint64_t op, uint64_t x, uint64_t y,
                           uint64_t scale, uint64_t strengths, uint64_t qp, uint64_t boundary)
{
    const AVCDeblockDirection *d = avc_dir(ctx);
    const unsigned int pitch = d->stride[plane != 0];
    uint8_t *p = d->plane[plane] + (x << d->h->pixel_shift) + y * pitch;
    LOCAL_ALIGNED(8, int16_t, bs, [4]);
    for (int i = 0; i < 4; i++)
        bs[i] = (strengths >> (4*i)) & 15;
    switch (op) {
    case 0: filter_mb_edgev(p, pitch*scale, bs, qp, d->a, d->b, d->h, boundary); break;
    case 1: filter_mb_edgecv(p, pitch*scale, bs, qp, d->a, d->b, d->h, boundary); break;
    case 2: filter_mb_edgeh(p, pitch*scale, bs, qp, d->a, d->b, d->h, boundary); break;
    case 3: filter_mb_edgech(p, pitch*scale, bs, qp, d->a, d->b, d->h, boundary); break;
    }
    return true;
}

bool ff_vive_avc_dir_trace(uint64_t ctx, uint64_t dir, uint64_t qp, uint64_t stride,
                           uint64_t strengths, uint64_t detailed)
{
    const AVCDeblockDirection *d av_unused = avc_dir(ctx);
    ff_tlog(d->h->avctx, "filter mb:%d/%d dir:%d, QPy:%d ls:%d uvls:%d", d->x, d->y,
            (int)dir, (int)qp, (int)(stride*d->stride[0]), (int)(stride*d->stride[1]));
    if (detailed) {
        for (int i = 0; i < 4; i++)
            ff_tlog(d->h->avctx, " bS[%d]:%d", i, (int)((strengths >> (i*4)) & 15));
        ff_tlog(d->h->avctx, "\n");
    }
    return true;
}

static inline void avc_filter_direction(const H264Context *h, const H264SliceContext *sl,
                                        int x, int y, uint8_t *luma, uint8_t *cb, uint8_t *cr,
                                        unsigned int pitch, unsigned int uv_pitch, int mb, int type,
                                        int limit, int first, int a, int b, int chroma, int dir)
{
    AVCDeblockDirection job = {h, {luma, cb, cr}, {pitch, uv_pitch}, x, y, a, b};
    av_assert0(vive_avc_deblock_direction((uintptr_t)&job,
                  sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                  (const uint8_t *)sl->ref_cache, sizeof(sl->ref_cache),
                  (const uint8_t *)sl->mv_cache, sizeof(sl->mv_cache),
                  dir, mb, y, h->mb_stride, sl->top_mb_xy, sl->left_type[LTOP], sl->top_type, type,
                  FRAME_MBAFF(h), h->picture_structure != PICT_FRAME, CABAC(h), sl->cbp,
                  sl->list_count, limit, HAVE_BIGENDIAN, h->cur_pic.qscale_table[mb],
                  sl->chroma_qp[0], sl->chroma_qp[1], h->ps.sps->chroma_format_idc, chroma, first));
}
