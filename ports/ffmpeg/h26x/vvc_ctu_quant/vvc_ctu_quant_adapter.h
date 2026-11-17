/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu_quant.h"

static VVCLocalContext *vcq_context(uint64_t job) { return (VVCLocalContext *)(uintptr_t)job; }

static void vcq_mark_transform(uint8_t *map, const VVCFrameContext *fc, const TransformBlock *tb,
                               int value, int fill_tail)
{
    const VVCPPS *pps = fc->ps.pps;
    const VVCSPS *sps = fc->ps.sps;
    av_assert0(vive_vvc_ctu_fill_transform(map, (size_t)pps->min_tu_height * pps->min_tu_width,
              tb->x0, tb->y0, tb->tb_width, tb->tb_height, sps->hshift[tb->c_idx], sps->vshift[tb->c_idx],
              pps->min_tu_width, value, fill_tail));
}
static void set_tb_size(const VVCFrameContext *fc, const TransformBlock *tb)
{
    const int ch = tb->c_idx != LUMA;
    vcq_mark_transform(fc->tab.tb_width[ch], fc, tb, tb->tb_width, 0);
    vcq_mark_transform(fc->tab.tb_height[ch], fc, tb, tb->tb_height, 0);
}
static void set_tb_tab(uint8_t *tab, uint8_t value, const VVCFrameContext *fc, const TransformBlock *tb)
{
    vcq_mark_transform(tab, fc, tb, value, 1);
}
static void set_cb_tab(const VVCLocalContext *lc, uint8_t *tab, const uint8_t value)
{
    const VVCPPS *pps = lc->fc->ps.pps;
    const CodingUnit *cu = lc->cu;
    av_assert0(vive_vvc_ctu_fill_coding(tab, (size_t)pps->min_cb_height * pps->min_cb_width,
               cu->x0, cu->y0, cu->cb_width, cu->cb_height, lc->fc->ps.sps->min_cb_log2_size_y,
               pps->min_cb_width, value));
}
bool ff_vive_vcq_luma(uint64_t j, uint64_t *x, uint64_t *y, uint64_t *gx, uint64_t *gy,
                      uint64_t *ctb, uint64_t *grid, uint64_t *enabled, uint64_t *first,
                      uint64_t *slice, uint64_t *prior, uint64_t *off, uint64_t *above, uint64_t *west)
{
    const VVCLocalContext *lc = vcq_context(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    *x = lc->cu->x0; *y = lc->cu->y0;
    *gx = lc->parse.cu_qg_top_left_x; *gy = lc->parse.cu_qg_top_left_y;
    *ctb = sps->ctb_log2_size_y; *grid = sps->min_cb_log2_size_y;
    *enabled = lc->fc->ps.pps->r->pps_cu_qp_delta_enabled_flag;
    *first = lc->ep->is_first_qg; *slice = lc->sc->sh.slice_qp_y; *prior = lc->ep->qp_y;
    *off = sps->qp_bd_offset; *above = lc->na.cand_up; *west = lc->na.cand_left;
    return true;
}
bool ff_vive_vcq_chroma(uint64_t j, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                        uint64_t *tree, uint64_t *prior, uint64_t *off, uint64_t *joint)
{
    const VVCLocalContext *lc = vcq_context(j);
    const CodingUnit *cu = lc->cu;
    *x = cu->x0; *y = cu->y0; *w = cu->cb_width; *h = cu->cb_height;
    *tree = cu->tree_type; *prior = lc->ep->qp_y; *off = lc->fc->ps.sps->qp_bd_offset;
    *joint = lc->fc->ps.sps->r->sps_joint_cbcr_enabled_flag;
    return true;
}
bool ff_vive_vcq_chroma_entry(uint64_t j, uint64_t c, uint64_t index, uint64_t *base,
                              uint64_t *pps, uint64_t *slice, uint64_t *local)
{
    const VVCLocalContext *lc = vcq_context(j);
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    const int offsets[] = { sh->sh_cb_qp_offset, sh->sh_cr_qp_offset, sh->sh_joint_cbcr_qp_offset };
    *base = lc->fc->ps.sps->chroma_qp_table[c][index];
    *pps = lc->fc->ps.pps->chroma_qp_offset[c]; *slice = offsets[c]; *local = lc->parse.chroma_qp_offset[c];
    return true;
}

bool ff_vive_vcq_previous(uint64_t j, uint64_t x, uint64_t y, uint64_t *sample)
{
    const VVCFrameContext *fc = vcq_context(j)->fc;
    *sample = fc->tab.qp[LUMA][x + y * fc->ps.pps->min_cb_width];
    return true;
}

bool ff_vive_vcq_tile(uint64_t j, uint64_t x, uint64_t *start)
{
    *start = vcq_context(j)->fc->ps.pps->ctb_to_col_bd[x];
    return true;
}

bool ff_vive_vcq_prior(uint64_t j, uint64_t value)
{
    vcq_context(j)->ep->qp_y = (int)(int64_t)value;
    return true;
}

bool ff_vive_vcq_finish_first(uint64_t j)
{
    vcq_context(j)->ep->is_first_qg = 0;
    return true;
}

bool ff_vive_vcq_delta_abs(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_cu_qp_delta_abs(vcq_context(j));
    return true;
}

bool ff_vive_vcq_delta_negative(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_cu_qp_delta_sign_flag(vcq_context(j));
    return true;
}

bool ff_vive_vcq_mark_delta(uint64_t j)
{
    vcq_context(j)->parse.is_cu_qp_delta_coded = 1;
    return true;
}

bool ff_vive_vcq_publish_y(uint64_t j, uint64_t qp)
{
    VVCLocalContext *lc = vcq_context(j);
    set_cb_tab(lc, (uint8_t *)lc->fc->tab.qp[LUMA], qp);
    lc->cu->qp[LUMA] = (int)(int64_t)qp;
    return true;
}

bool ff_vive_vcq_center(uint64_t j, uint64_t x, uint64_t y, uint64_t *qp)
{
    *qp = ff_vvc_get_qPy(vcq_context(j)->fc, x, y);
    return true;
}

bool ff_vive_vcq_publish_c(uint64_t j, uint64_t c, uint64_t qp)
{
    vcq_context(j)->cu->qp[c] = qp;
    return true;
}

static int set_qp_y(VVCLocalContext *lc, const int x, const int y, const int has_delta)
{
    uint64_t status;
    av_assert0(vive_vvc_ctu_luma_qp((uintptr_t)lc, x, y, has_delta, (uint64_t)AVERROR_INVALIDDATA, &status));
    return (int)(int64_t)status;
}
static void set_qp_c_tab(const VVCLocalContext *lc, const TransformUnit *tu, const TransformBlock *tb)
{
    uint64_t index;
    av_assert0(vive_vvc_ctu_chroma_qp_index(tb->c_idx, tu->joint_cbcr_residual_flag,
                                          tu->coded_flag[CB], tu->coded_flag[CR], &index));
    set_tb_tab((uint8_t *)lc->fc->tab.qp[tb->c_idx], lc->cu->qp[index], lc->fc, tb);
}
static void set_qp_c(VVCLocalContext *lc)
{
    av_assert0(vive_vvc_ctu_chroma_qp((uintptr_t)lc));
}
