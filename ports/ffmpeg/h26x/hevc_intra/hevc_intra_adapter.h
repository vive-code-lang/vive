/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_INTRA_LOCAL
#include VIVE_HEVC_INTRA_LOCAL
#else
#include "hevc_intra.h"
#endif

static void checked_intra(HEVCLocalContext *lc, const HEVCPPS *pps,
                          int x, int y, int chroma, int log_n, int depth)
{
    const HEVCSPS *sps = pps->sps;
    const HEVCFrame *pic = lc->parent->cur_frame;
    const int hs = sps->hshift[chroma], vs = sps->vshift[chroma];
    const ptrdiff_t stride = pic->f->linesize[chroma];
    uint64_t rewind, span, pos, motion, zscan;
    uint8_t top[(2 * MAX_TB_SIZE + 1) * 2], left[sizeof(top)];
    av_assert0(vive_hevc_intra_frame_window(sps->width, sps->height, hs, vs, depth, x, y, stride,
        sps->min_pu_width, sps->min_pu_height, sps->tb_mask, &rewind, &span, &pos, &motion, &zscan));
    av_assert0(vive_hevc_intra(pic->f->data[chroma] - (ptrdiff_t)rewind, span, top, sizeof(top), left, sizeof(left),
        (const uint8_t *)pic->tab_mvf, motion * sizeof(MvField),
        (const uint8_t *)pps->min_tb_addr_zs_tab, zscan * sizeof(int),
        pos, stride, x, y, sps->width, sps->height, hs, vs, log_n, depth, HAVE_BIGENDIAN,
        sps->log2_min_tb_size, sps->tb_mask, sps->log2_min_pu_size, sps->min_pu_width,
        sps->min_pu_height, sizeof(MvField), offsetof(MvField, pred_flag), chroma,
        lc->na.cand_bottom_left, lc->na.cand_left, lc->na.cand_up_left, lc->na.cand_up, lc->na.cand_up_right,
        pps->constrained_intra_pred_flag, lc->tu.intra_pred_mode, lc->tu.intra_pred_mode_c,
        sps->chroma_format_idc, sps->intra_smoothing_disabled, sps->strong_intra_smoothing_enabled));
}

static void checked_intra_pixels(uint8_t *p, const uint8_t *t, const uint8_t *l,
                                 ptrdiff_t stride, int log_n, int depth, int mode, int chroma)
{
    uint64_t origin, bytes, pitch, back, refs, bias;
    av_assert0(vive_hevc_intra_pixel_window(stride, log_n, depth, mode, &origin, &bytes, &pitch, &back, &refs, &bias));
    av_assert0(vive_hevc_intra_predict(t - (ptrdiff_t)back, refs, l - (ptrdiff_t)back, refs,
        p - (ptrdiff_t)origin, bytes, origin, pitch, log_n, depth, HAVE_BIGENDIAN, mode, chroma, bias));
}

#define VIVE_HEVC_PRED_SIZE(D,L)                                               \
static void full_##D##_##L(HEVCLocalContext *lc, const HEVCPPS *pps, int x, int y, int c) \
{ checked_intra(lc, pps, x, y, c, L, D); }                                    \
static void planar_##D##_##L(uint8_t *p, const uint8_t *t, const uint8_t *l, ptrdiff_t s) \
{ checked_intra_pixels(p, t, l, s, L, D, 0, 0); }                             \
static void angle_##D##_##L(uint8_t *p, const uint8_t *t, const uint8_t *l, ptrdiff_t s, int c, int m) \
{ checked_intra_pixels(p, t, l, s, L, D, m, c); }
#define VIVE_HEVC_PRED_DEPTH(D)                                                \
VIVE_HEVC_PRED_SIZE(D,2) VIVE_HEVC_PRED_SIZE(D,3) VIVE_HEVC_PRED_SIZE(D,4) VIVE_HEVC_PRED_SIZE(D,5) \
static void dc_##D(uint8_t *p, const uint8_t *t, const uint8_t *l, ptrdiff_t s, int n, int c) \
{ checked_intra_pixels(p, t, l, s, n, D, 1, c); }
VIVE_HEVC_PRED_DEPTH(8)
VIVE_HEVC_PRED_DEPTH(9)
VIVE_HEVC_PRED_DEPTH(10)
VIVE_HEVC_PRED_DEPTH(12)

#define FOUR_SIZES(F,D) { F##_##D##_2, F##_##D##_3, F##_##D##_4, F##_##D##_5 }
#define PREDICTORS(D) { .intra_pred = FOUR_SIZES(full,D), .pred_planar = FOUR_SIZES(planar,D), \
                        .pred_angular = FOUR_SIZES(angle,D), .pred_dc = dc_##D }
static void checked_hevc_pred_init(HEVCPredContext *hpc, int depth)
{
    static const HEVCPredContext tables[] = { PREDICTORS(8), PREDICTORS(9), PREDICTORS(10), PREDICTORS(12) };
    uint64_t slot;
    av_assert0(vive_hevc_intra_format(depth, &slot));
    *hpc = tables[slot];
}
#undef PREDICTORS
#undef FOUR_SIZES
#undef VIVE_HEVC_PRED_DEPTH
#undef VIVE_HEVC_PRED_SIZE
