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
    const int unit = 1 + (depth > 8), n = 1 << log_n;
    const int rows = AV_CEIL_RSHIFT(sps->height, vs);
    const int cols = AV_CEIL_RSHIFT(sps->width, hs);
    const ptrdiff_t stride = pic->f->linesize[chroma];
    const ptrdiff_t delta = (rows - 1) * stride;
    const ptrdiff_t low = FFMIN(delta, 0);
    uint8_t *frame = pic->f->data[chroma];
    const ptrdiff_t pos = (y >> vs) * stride + (x >> hs) * unit - low;
    const size_t len = FFABS(delta) + (size_t)cols * unit;
    const size_t edge = (2 * n + 1) * unit;
    uint8_t top[(2 * MAX_TB_SIZE + 1) * 2], left[(2 * MAX_TB_SIZE + 1) * 2];
    const int flags = !!lc->na.cand_bottom_left | !!lc->na.cand_left << 1 |
                      !!lc->na.cand_up_left << 2 | !!lc->na.cand_up << 3 | !!lc->na.cand_up_right << 4;
    const size_t mv_count = (size_t)sps->min_pu_width * sps->min_pu_height;
    const size_t zs_side = sps->tb_mask + 2;
    av_assert0(vive_hevc_intra(frame + low, len, top, edge, left, edge,
        (const uint8_t *)pic->tab_mvf, mv_count * sizeof(MvField),
        (const uint8_t *)pps->min_tb_addr_zs_tab, zs_side * zs_side * sizeof(int),
        pos, stride, x, y, sps->width, sps->height, hs, vs, log_n, depth, HAVE_BIGENDIAN,
        sps->log2_min_tb_size, sps->tb_mask, sps->log2_min_pu_size, sps->min_pu_width,
        sps->min_pu_height, sizeof(MvField), offsetof(MvField, pred_flag), chroma, flags,
        pps->constrained_intra_pred_flag, chroma ? lc->tu.intra_pred_mode_c : lc->tu.intra_pred_mode,
        sps->chroma_format_idc, sps->intra_smoothing_disabled, sps->strong_intra_smoothing_enabled));
}

static void checked_intra_pixels(uint8_t *p, const uint8_t *t, const uint8_t *l,
                                 ptrdiff_t stride, int log_n, int depth, int mode, int chroma)
{
    const ptrdiff_t n = 1 << log_n, unit = 1 + (depth > 8);
    const ptrdiff_t step = stride * unit, delta = (n - 1) * step, low = FFMIN(delta, 0);
    const size_t bias = mode >= 2;
    const size_t refs = (mode == 0 ? n + 1 : mode == 1 ? n : 2 * n + 1) * unit;
    av_assert0(vive_hevc_intra_predict(t - bias * unit, refs, l - bias * unit, refs,
        p + low, FFABS(delta) + n * unit, -low, step, log_n, depth, HAVE_BIGENDIAN, mode, chroma, bias));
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

#define VIVE_HEVC_PRED_SET(D,L)                                                \
    hpc->intra_pred[L-2] = full_##D##_##L;                                     \
    hpc->pred_planar[L-2] = planar_##D##_##L;                                  \
    hpc->pred_angular[L-2] = angle_##D##_##L;
#define VIVE_HEVC_PRED_BIND(D) VIVE_HEVC_PRED_SET(D,2) VIVE_HEVC_PRED_SET(D,3) \
                               VIVE_HEVC_PRED_SET(D,4) VIVE_HEVC_PRED_SET(D,5) \
                               hpc->pred_dc = dc_##D;
static void checked_hevc_pred_init(HEVCPredContext *hpc, int depth)
{
    switch (depth) {
    case 9: VIVE_HEVC_PRED_BIND(9) break;
    case 10: VIVE_HEVC_PRED_BIND(10) break;
    case 12: VIVE_HEVC_PRED_BIND(12) break;
    default: VIVE_HEVC_PRED_BIND(8) break;
    }
}
#undef VIVE_HEVC_PRED_BIND
#undef VIVE_HEVC_PRED_SET
#undef VIVE_HEVC_PRED_DEPTH
#undef VIVE_HEVC_PRED_SIZE
