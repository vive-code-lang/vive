/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu_intra.h"
static VVCLocalContext *vci(uint64_t h) { return (VVCLocalContext *)(uintptr_t)h; }
static const TransformUnit *vci_tu(uint64_t h) { return (const TransformUnit *)(uintptr_t)h; }

bool ff_vive_vci_block(uint64_t j, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *tree,
                       uint64_t *format, uint64_t *hs, uint64_t *vs, uint64_t *grid, uint64_t *ctb)
{
    const VVCLocalContext *lc = vci(j);
    const CodingUnit *cu = lc->cu;
    const VVCSPS *sps = lc->fc->ps.sps;
    *x = cu->x0; *y = cu->y0; *w = cu->cb_width; *h = cu->cb_height; *tree = cu->tree_type;
    *format = sps->r->sps_chroma_format_idc; *hs = sps->hshift[1]; *vs = sps->vshift[1];
    *grid = sps->min_cb_log2_size_y; *ctb = sps->ctb_log2_size_y;
    return true;
}

bool ff_vive_vci_tools(uint64_t j, uint64_t *bd, uint64_t *mip, uint64_t *mrl, uint64_t *isp, uint64_t *ts,
                       uint64_t *tb, uint64_t *cclm, uint64_t *dual, uint64_t *intra)
{
    const VVCLocalContext *lc = vci(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    *bd = sps->r->sps_bdpcm_enabled_flag; *mip = sps->r->sps_mip_enabled_flag;
    *mrl = sps->r->sps_mrl_enabled_flag; *isp = sps->r->sps_isp_enabled_flag;
    *ts = sps->max_ts_size; *tb = sps->max_tb_size_y;
    *cclm = sps->r->sps_cclm_enabled_flag; *dual = sps->r->sps_qtbtt_dual_tree_intra_flag; *intra = IS_I(lc->sc->sh.r);
    return true;
}

bool ff_vive_vci_current(uint64_t j, uint64_t *act, uint64_t *by, uint64_t *bc, uint64_t *mip)
{
    const CodingUnit *cu = vci(j)->cu;
    *act = cu->act_enabled_flag; *by = cu->bdpcm_flag[LUMA]; *bc = cu->bdpcm_flag[CHROMA]; *mip = cu->intra_mip_flag;
    return true;
}

bool ff_vive_vci_adjacent(uint64_t j, uint64_t *west)
{
    *west = vci(j)->ctb_left_flag;
    return true;
}

bool ff_vive_vci_sample(uint64_t j, uint64_t xcb, uint64_t ycb, uint64_t *pred, uint64_t *mip,
                        uint64_t *mode)
{
    const VVCFrameContext *fc = vci(j)->fc;
    const size_t i = xcb + ycb * fc->ps.pps->min_cb_width;
    *pred = fc->tab.cpm[LUMA][i]; *mip = fc->tab.imf[i]; *mode = fc->tab.ipm[i];
    return true;
}

bool ff_vive_vci_cells(uint64_t j, uint64_t x64, uint64_t y64, uint64_t y32, uint64_t grid, uint64_t *depth,
                       uint64_t *width, uint64_t *height, uint64_t *hw, uint64_t *hh, uint64_t *s64,
                       uint64_t *s32)
{
    const VVCFrameContext *fc = vci(j)->fc;
    const int pitch = fc->ps.pps->min_cb_width;
    const int col = x64 >> grid;
    const int i64 = col + (y64 >> grid) * pitch, i32 = col + (y32 >> grid) * pitch;
    *depth = fc->tab.cqt_depth[1][i64]; *width = fc->tab.cb_width[1][i64]; *height = fc->tab.cb_height[1][i64];
    *hw = fc->tab.cb_width[1][i32]; *hh = fc->tab.cb_height[1][i32];
    *s64 = TAB_MSM(fc, 0, x64, y64); *s32 = TAB_MSM(fc, 1, x64, y32);
    return true;
}

bool ff_vive_vci_lcell(uint64_t j, uint64_t x64, uint64_t y64, uint64_t grid, uint64_t *depth, uint64_t *w,
                       uint64_t *h)
{
    const VVCFrameContext *fc = vci(j)->fc;
    const size_t i = (x64 >> grid) + (y64 >> grid) * fc->ps.pps->min_cb_width;
    *depth = fc->tab.cqt_depth[0][i]; *w = fc->tab.cb_width[0][i]; *h = fc->tab.cb_height[0][i];
    return true;
}

bool ff_vive_vci_isp_map(uint64_t j, uint64_t x64, uint64_t y64, uint64_t *used)
{
    const VVCFrameContext *fc = vci(j)->fc;
    *used = TAB_ISPMF(fc, x64, y64);
    return true;
}

bool ff_vive_vci_store_bd_y(uint64_t j, uint64_t b)
{
    vci(j)->cu->bdpcm_flag[LUMA] = b;
    return true;
}

bool ff_vive_vci_store_bd_c(uint64_t j, uint64_t b)
{
    vci(j)->cu->bdpcm_flag[CB] = vci(j)->cu->bdpcm_flag[CR] = b;
    return true;
}

bool ff_vive_vci_mip(uint64_t j, uint64_t *b)
{
    VVCLocalContext *lc = vci(j);
    *b = ff_vvc_intra_mip_flag(lc, lc->fc->tab.imf);
    return true;
}

bool ff_vive_vci_store_mip(uint64_t j, uint64_t b)
{
    vci(j)->cu->intra_mip_flag = b;
    return true;
}

bool ff_vive_vci_fill_mip(uint64_t j, uint64_t b)
{
    VVCLocalContext *lc = vci(j);
    set_cb_tab(lc, lc->fc->tab.imf, b);
    return true;
}

bool ff_vive_vci_set_ref(uint64_t j, uint64_t value)
{
    vci(j)->cu->intra_luma_ref_idx = value;
    return true;
}

bool ff_vive_vci_store_isp(uint64_t j, uint64_t x, uint64_t y, uint64_t value)
{
    VVCFrameContext *fc = vci(j)->fc;
    TAB_ISPMF(fc, x, y) = value;
    return true;
}

bool ff_vive_vci_partition(uint64_t j, uint64_t active)
{
    VVCLocalContext *lc = vci(j);
    CodingUnit *cu = lc->cu;
    cu->isp_split_type = ff_vvc_isp_split_type(lc, active);
    cu->num_intra_subpartitions = get_num_intra_subpartitions(cu->isp_split_type, cu->cb_width, cu->cb_height);
    return true;
}

bool ff_vive_vci_not_planar(uint64_t j, uint64_t isp, uint64_t *v)
{
    *v = ff_vvc_intra_luma_not_planar_flag(vci(j), isp);
    return true;
}

bool ff_vive_vci_publish_y(uint64_t j, uint64_t v)
{
    VVCLocalContext *lc = vci(j);
    lc->cu->intra_pred_mode_y = v;
    set_cb_tab(lc, lc->fc->tab.ipm, v);
    return true;
}

bool ff_vive_vci_set_direct(uint64_t j, uint64_t b)
{
    vci(j)->cu->mip_chroma_direct_flag = b;
    return true;
}

bool ff_vive_vci_publish_c(uint64_t j, uint64_t v)
{
    vci(j)->cu->intra_pred_mode_c = (int)(int64_t)v;
    return true;
}

bool ff_vive_vci_transform(uint64_t j, uint64_t *w, uint64_t *h, uint64_t *tree, uint64_t *pred,
                           uint64_t *mip, uint64_t *split, uint64_t *parts, uint64_t *sbt, uint64_t *first)
{
    const CodingUnit *cu = vci(j)->cu;
    *w = cu->cb_width; *h = cu->cb_height; *tree = cu->tree_type; *pred = cu->pred_mode;
    *mip = cu->intra_mip_flag; *split = cu->isp_split_type; *parts = cu->num_intra_subpartitions;
    *sbt = cu->sbt_flag; *first = (uintptr_t)cu->tus.head;
    return true;
}

bool ff_vive_vci_low(uint64_t j, uint64_t *enabled, uint64_t *limit, uint64_t *hs, uint64_t *vs,
                     uint64_t *dc, uint64_t *zero)
{
    const VVCLocalContext *lc = vci(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    *enabled = sps->r->sps_lfnst_enabled_flag; *limit = sps->max_tb_size_y; *hs = sps->hshift[1]; *vs = sps->vshift[1];
    *dc = lc->parse.lfnst_dc_only; *zero = lc->parse.lfnst_zero_out_sig_coeff_flag;
    return true;
}

bool ff_vive_vci_apply(uint64_t j, uint64_t y, uint64_t cb)
{
    CodingUnit *cu = vci(j)->cu;
    cu->apply_lfnst_flag[LUMA] = y; cu->apply_lfnst_flag[CB] = cu->apply_lfnst_flag[CR] = cb;
    return true;
}

bool ff_vive_vci_tu(uint64_t t, uint64_t *next, uint64_t *blocks)
{
    const TransformUnit *tu = vci_tu(t);
    *next = (uintptr_t)tu->next; *blocks = tu->nb_tbs;
    return true;
}

bool ff_vive_vci_ts(uint64_t t, uint64_t i, uint64_t *coded, uint64_t *ts)
{
    const TransformUnit *tu = vci_tu(t);
    const TransformBlock *tb = &tu->tbs[i];
    *coded = tu->coded_flag[tb->c_idx]; *ts = tb->ts;
    return true;
}

bool ff_vive_vci_lfnst(uint64_t j, uint64_t dual, uint64_t *v)
{
    *v = ff_vvc_lfnst_idx(vci(j), dual);
    return true;
}

bool ff_vive_vci_mts_info(uint64_t j, uint64_t *lfnst, uint64_t *zero, uint64_t *dc, uint64_t *inter,
                          uint64_t *intra, uint64_t *skip)
{
    const VVCLocalContext *lc = vci(j);
    const H266RawSPS *sps = lc->fc->ps.sps->r;
    *lfnst = lc->cu->lfnst_idx; *zero = lc->parse.mts_zero_out_sig_coeff_flag; *dc = lc->parse.mts_dc_only;
    *inter = sps->sps_explicit_mts_inter_enabled_flag; *intra = sps->sps_explicit_mts_intra_enabled_flag;
    *skip = lc->cu->tus.head->tbs[0].ts;
    return true;
}

bool ff_vive_vci_bd_y(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_bdpcm_luma_flag(vci(j));
    return true;
}

bool ff_vive_vci_dir_y(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_bdpcm_luma_dir_flag(vci(j));
    return true;
}

bool ff_vive_vci_bd_c(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_bdpcm_chroma_flag(vci(j));
    return true;
}

bool ff_vive_vci_dir_c(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_bdpcm_chroma_dir_flag(vci(j));
    return true;
}

bool ff_vive_vci_transpose(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_mip_transposed_flag(vci(j));
    return true;
}

bool ff_vive_vci_mip_mode(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_mip_mode(vci(j));
    return true;
}

bool ff_vive_vci_ref(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_luma_ref_idx(vci(j));
    return true;
}

bool ff_vive_vci_isp(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_subpartitions_mode_flag(vci(j));
    return true;
}

bool ff_vive_vci_mpm(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_luma_mpm_flag(vci(j));
    return true;
}

bool ff_vive_vci_index(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_luma_mpm_idx(vci(j));
    return true;
}

bool ff_vive_vci_remainder(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_luma_mpm_remainder(vci(j));
    return true;
}

bool ff_vive_vci_cclm(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_cclm_mode_flag(vci(j));
    return true;
}

bool ff_vive_vci_cclm_index(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_cclm_mode_idx(vci(j));
    return true;
}

bool ff_vive_vci_chroma_bin(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_intra_chroma_pred_mode(vci(j));
    return true;
}

bool ff_vive_vci_mts(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_mts_idx(vci(j));
    return true;
}

static int lfnst_idx_decode(VVCLocalContext *lc)
{
    uint64_t index;
    av_assert0(vive_vvc_ctu_lfnst((uintptr_t)lc, &index));
    return index;
}
static MtsIdx mts_idx_decode(VVCLocalContext *lc)
{
    uint64_t index;
    av_assert0(vive_vvc_ctu_mts((uintptr_t)lc, &index));
    return index;
}
static void intra_luma_pred_modes(VVCLocalContext *lc)
{
    av_assert0(vive_vvc_ctu_intra_y((uintptr_t)lc));
}
static void intra_chroma_pred_modes(VVCLocalContext *lc)
{
    av_assert0(vive_vvc_ctu_intra_c((uintptr_t)lc));
}
