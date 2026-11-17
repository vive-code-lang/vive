/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_MVPRED_ADAPTER_H
#define FF_VIVE_AVC_MVPRED_ADAPTER_H
#ifdef VIVE_AVC_MVPRED_LOCAL
#include VIVE_AVC_MVPRED_LOCAL
#else
#include <vive_avc_mvpred.h>
#endif

/* These lengths match ff_h264_alloc_tables and init_table_pools. The
 * picture pointers already skip the native leading padding. */
typedef struct FFViveMvPicture {
    const uint8_t *kinds, *blocks, *vectors, *refs;
    size_t kinds_size, blocks_size, vectors_size, refs_size;
} FFViveMvPicture;

static inline FFViveMvPicture ff_vive_mv_picture(const H264Context *h, const H264Picture *p, int list)
{
    size_t mbs = (size_t)h->mb_stride * h->mb_height;
    size_t vectors = ((size_t)4 * h->mb_width + 1) * h->mb_height * 4;
    return (FFViveMvPicture) {
        p ? (const uint8_t *)p->mb_type : NULL, (const uint8_t *)h->mb2b_xy,
        p ? (const uint8_t *)p->motion_val[list] : NULL, p ? (const uint8_t *)p->ref_index[list] : NULL,
        p && p->mb_type ? mbs * sizeof(*p->mb_type) : 0,
        h->mb2b_xy ? (mbs + h->mb_stride) * sizeof(*h->mb2b_xy) : 0,
        p && p->motion_val[list] ? vectors * sizeof(*p->motion_val[list]) : 0,
        p && p->ref_index[list] ? mbs * 4 : 0,
    };
}

static inline void ff_vive_mv_predict(const H264Context *h, H264SliceContext *sl, int n, int width,
                                      int shape, int list, int ref, int *mx, int *my)
{
    FFViveMvPicture p = ff_vive_mv_picture(h, h->cur_pic_ptr, list);
    uint64_t mv;
    av_assert0(vive_avc_predict_vector((const uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
        (uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]), p.kinds, p.kinds_size,
        p.blocks, p.blocks_size, p.vectors, p.vectors_size, p.refs, p.refs_size,
        n, width, shape, list, ref, FRAME_MBAFF(h), MB_FIELD(sl), sl->left_type[LTOP],
        sl->left_mb_xy[LTOP], sl->left_mb_xy[LBOT], h->mb_stride, sl->mb_y & 1, h->b_stride,
        HAVE_BIGENDIAN, &mv));
    *mx = (int16_t)mv;
    *my = (int16_t)(mv >> 16);
}

static av_always_inline void pred_motion(const H264Context *h, H264SliceContext *sl, int n,
                                         int width, int list, int ref, int *mx, int *my)
{
    ff_vive_mv_predict(h, sl, n, width, 0, list, ref, mx, my);
}

static av_always_inline void pred_16x8_motion(const H264Context *h, H264SliceContext *sl, int n,
                                              int list, int ref, int *mx, int *my)
{
    ff_vive_mv_predict(h, sl, n, 4, 1, list, ref, mx, my);
}

static av_always_inline void pred_8x16_motion(const H264Context *h, H264SliceContext *sl, int n,
                                              int list, int ref, int *mx, int *my)
{
    ff_vive_mv_predict(h, sl, n, 2, 2, list, ref, mx, my);
}

static av_always_inline void ff_vive_predict_skip(const H264Context *h, H264SliceContext *sl)
{
    const FFViveMvPicture p = ff_vive_mv_picture(h, &h->cur_pic, 0);
    const uint32_t neighbors[][2] = {
        { sl->left_type[LTOP], sl->left_mb_xy[LTOP] }, { sl->top_type, sl->top_mb_xy },
        { sl->topright_type, sl->topright_mb_xy }, { sl->topleft_type, sl->topleft_mb_xy }
    };
    av_assert0(vive_avc_predict_pskip((uint8_t *)sl->ref_cache[0], sizeof(sl->ref_cache[0]),
        (uint8_t *)sl->mv_cache[0], sizeof(sl->mv_cache[0]), (const uint8_t *)neighbors,
        sizeof(neighbors), sl->left_block, sl->left_block ? 1 : 0, p.blocks, p.blocks_size,
        p.vectors, p.vectors_size, p.refs, p.refs_size, sl->topleft_partition,
        FRAME_MBAFF(h), MB_FIELD(sl), h->b_stride, HAVE_BIGENDIAN));
}
#endif
