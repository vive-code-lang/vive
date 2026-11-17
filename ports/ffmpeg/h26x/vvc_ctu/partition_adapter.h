/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu.h"

static VVCLocalContext *vct_context(uint64_t job)
{
    return (VVCLocalContext *)(uintptr_t)job;
}

bool ff_vive_vct_limits(uint64_t job, uint64_t ch, uint64_t *pw, uint64_t *ph,
                       uint64_t *hs, uint64_t *vs, uint64_t *min_cb, uint64_t *min_qt,
                       uint64_t *max_bt, uint64_t *max_tt, uint64_t *max_mtt,
                       uint64_t *intra, uint64_t *dual, uint64_t *format)
{
    const VVCLocalContext *lc = vct_context(job);
    const VVCSPS *sps = lc->fc->ps.sps;
    const VVCSH *sh = &lc->sc->sh;
    *pw = lc->fc->ps.pps->width;
    *ph = lc->fc->ps.pps->height;
    *hs = sps->hshift[1];
    *vs = sps->vshift[1];
    *min_cb = sps->min_cb_size_y;
    *min_qt = sh->min_qt_size[ch];
    *max_bt = sh->max_bt_size[ch];
    *max_tt = sh->max_tt_size[ch];
    *max_mtt = sh->max_mtt_depth[ch];
    *intra = IS_I(sh->r);
    *dual = sps->r->sps_qtbtt_dual_tree_intra_flag;
    *format = sps->r->sps_chroma_format_idc;
    return true;
}

bool ff_vive_vct_groups(uint64_t job, uint64_t *ye, uint64_t *yd, uint64_t *ce, uint64_t *cd)
{
    const VVCLocalContext *lc = vct_context(job);
    const VVCSH *sh = &lc->sc->sh;
    *ye = lc->fc->ps.pps->r->pps_cu_qp_delta_enabled_flag;
    *yd = sh->cu_qp_delta_subdiv;
    *ce = sh->r->sh_cu_chroma_qp_offset_enabled_flag;
    *cd = sh->cu_chroma_qp_offset_subdiv;
    return true;
}

bool ff_vive_vct_reset_luma(uint64_t job, uint64_t x, uint64_t y)
{
    VVCLocalContext *lc = vct_context(job);
    lc->parse.is_cu_qp_delta_coded = 0;
    lc->parse.cu_qg_top_left_x = x;
    lc->parse.cu_qg_top_left_y = y;
    return true;
}

bool ff_vive_vct_reset_chroma(uint64_t job)
{
    VVCLocalContext *lc = vct_context(job);
    lc->parse.is_cu_chroma_qp_offset_coded = 0;
    memset(lc->parse.chroma_qp_offset, 0, sizeof(lc->parse.chroma_qp_offset));
    return true;
}

static VVCAllowedSplit vct_allowed(uint64_t m)
{
    return (VVCAllowedSplit){ .tth = m & 1, .bth = m >> 1 & 1, .ttv = m >> 2 & 1,
                              .btv = m >> 3 & 1, .qt = m >> 4 & 1 };
}

bool ff_vive_vct_split_flag(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                           uint64_t ch, uint64_t mask, uint64_t *value)
{
    VVCAllowedSplit allowed = vct_allowed(mask);
    *value = ff_vvc_split_cu_flag(vct_context(job), x, y, w, h, ch, &allowed);
    return true;
}

bool ff_vive_vct_split_kind(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                           uint64_t qt, uint64_t mtt, uint64_t ch, uint64_t mask, uint64_t *kind)
{
    VVCAllowedSplit allowed = vct_allowed(mask);
    *kind = ff_vvc_split_mode(vct_context(job), x, y, w, h, qt, mtt, ch, &allowed);
    return true;
}

bool ff_vive_vct_non_inter(uint64_t job, uint64_t x, uint64_t y, uint64_t ch, uint64_t *value)
{
    *value = ff_vvc_non_inter_flag(vct_context(job), x, y, ch);
    return true;
}

bool ff_vive_vct_store_msm(uint64_t job, uint64_t mtt, uint64_t x, uint64_t y, uint64_t split)
{
    VVCFrameContext *fc = vct_context(job)->fc;
    TAB_MSM(fc, mtt, x, y) = split;
    return true;
}

bool ff_vive_vct_leaf(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                     uint64_t qt, uint64_t tree, uint64_t mode, uint64_t *status)
{
    *status = hls_coding_unit(vct_context(job), x, y, w, h, qt, tree, mode);
    return true;
}

static int hls_coding_tree(VVCLocalContext *lc, int x, int y, int w, int h, int gy, int gc,
                           int sub, int qt, int mtt, int offset, int part, VVCSplitMode previous,
                           VVCTreeType tree, VVCModeType mode)
{
    uint64_t ret;
    av_assert0(vive_vvc_ctu_partition((uintptr_t)lc, x, y, w, h, gy, gc, sub,
                                     qt, mtt, offset, part, previous, tree, mode, &ret));
    return (int)(int64_t)ret;
}

static int dual_tree_implicit_qt_split(VVCLocalContext *lc, int x, int y, int size, int qt)
{
    uint64_t ret;
    av_assert0(vive_vvc_ctu_dual((uintptr_t)lc, x, y, size, qt, &ret));
    return (int)(int64_t)ret;
}

void ff_vvc_channel_range(int *start, int *end, const VVCTreeType tree, const uint8_t chroma)
{
    uint64_t a, b;
    av_assert0(vive_vvc_ctu_channel_range(tree, chroma, &a, &b));
    *start = a;
    *end = b;
}
