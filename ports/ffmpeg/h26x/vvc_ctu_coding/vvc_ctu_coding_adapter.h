/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu_coding.h"

static VVCLocalContext *vcu_lc(uint64_t j) { return (VVCLocalContext *)(uintptr_t)j; }
static CodingUnit *vcu_cu(uint64_t c) { return (CodingUnit *)(uintptr_t)c; }
static TransformUnit *vcu_tu(uint64_t t) { return (TransformUnit *)(uintptr_t)t; }

bool ff_vive_vcu_claim(uint64_t j, uint64_t *cu, uint64_t *prev, uint64_t *log, uint64_t *pitch)
{
    VVCLocalContext *lc = vcu_lc(j);
    *cu = (uintptr_t)av_refstruct_pool_get(lc->fc->cu_pool); *prev = (uintptr_t)lc->cu;
    *log = lc->fc->ps.sps->ctb_log2_size_y; *pitch = lc->fc->ps.pps->ctb_width;
    return true;
}

bool ff_vive_vcu_append(uint64_t previous, uint64_t cu)
{
    vcu_cu(previous)->next = vcu_cu(cu);
    return true;
}

bool ff_vive_vcu_first(uint64_t j, uint64_t index, uint64_t cu)
{
    vcu_lc(j)->fc->tab.cus[index] = vcu_cu(cu);
    return true;
}

bool ff_vive_vcu_init(uint64_t j, uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                      uint64_t depth, uint64_t tree, uint64_t ch)
{
    VVCLocalContext *lc = vcu_lc(j);
    CodingUnit *cu = vcu_cu(handle);
    cu->next = NULL; lc->cu = cu;
    memset(&cu->pu, 0, sizeof(cu->pu));
    lc->parse.prev_tu_cbf_y = 0;
    cu->sbt_flag = 0; cu->act_enabled_flag = 0;
    cu->tree_type = tree; cu->x0 = x; cu->y0 = y; cu->cb_width = w; cu->cb_height = h;
    cu->ch_type = ch; cu->cqt_depth = depth; cu->tus.head = cu->tus.tail = NULL;
    cu->bdpcm_flag[LUMA] = cu->bdpcm_flag[CB] = cu->bdpcm_flag[CR] = 0;
    cu->isp_split_type = ISP_NO_SPLIT; cu->intra_mip_flag = 0; cu->ciip_flag = 0;
    cu->coded_flag = 1; cu->num_intra_subpartitions = 1;
    return true;
}

bool ff_vive_vcu_stamp(uint64_t j, uint64_t handle)
{
    const VVCFrameContext *fc = vcu_lc(j)->fc;
    const VVCPPS *pps = fc->ps.pps;
    const CodingUnit *cu = vcu_cu(handle);
    const int ch = cu->ch_type;
    const size_t cells = (size_t)pps->min_cb_width * pps->min_cb_height;
    av_assert0(vive_vvc_ctu_positions((uint8_t *)fc->tab.cb_pos_x[ch], cells * sizeof(*fc->tab.cb_pos_x[ch]),
        (uint8_t *)fc->tab.cb_pos_y[ch], cells * sizeof(*fc->tab.cb_pos_y[ch]),
        fc->tab.cb_width[ch], cells, fc->tab.cb_height[ch], cells, fc->tab.cqt_depth[ch], cells,
        cu->x0, cu->y0, cu->cb_width, cu->cb_height, cu->cqt_depth,
        fc->ps.sps->min_cb_log2_size_y, pps->min_cb_width, HAVE_BIGENDIAN));
    return true;
}

bool ff_vive_vcu_state(uint64_t j, uint64_t *intra, uint64_t *ibc, uint64_t *plt, uint64_t *hs, uint64_t *vs,
                       uint64_t *format, uint64_t *act, uint64_t *sbt, uint64_t *limit)
{
    const VVCLocalContext *lc = vcu_lc(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    *intra = IS_I(lc->sc->sh.r); *ibc = sps->r->sps_ibc_enabled_flag; *plt = sps->r->sps_palette_enabled_flag;
    *hs = sps->hshift[CHROMA]; *vs = sps->vshift[CHROMA]; *format = sps->r->sps_chroma_format_idc;
    *act = sps->r->sps_act_enabled_flag; *sbt = sps->r->sps_sbt_enabled_flag; *limit = sps->max_tb_size_y;
    return true;
}

bool ff_vive_vcu_available(uint64_t j, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    ff_vvc_set_neighbour_available(vcu_lc(j), x, y, w, h);
    return true;
}

bool ff_vive_vcu_skip(uint64_t j, uint64_t *v)
{
    VVCLocalContext *lc = vcu_lc(j);
    *v = ff_vvc_cu_skip_flag(lc, lc->fc->tab.skip);
    return true;
}

bool ff_vive_vcu_set_skip(uint64_t j, uint64_t v)
{
    vcu_lc(j)->cu->skip_flag = v;
    return true;
}

bool ff_vive_vcu_mode_bin(uint64_t j, uint64_t ch, uint64_t *v)
{
    *v = ff_vvc_pred_mode_flag(vcu_lc(j), ch);
    return true;
}

bool ff_vive_vcu_ibc_bin(uint64_t j, uint64_t ch, uint64_t *v)
{
    *v = ff_vvc_pred_mode_ibc_flag(vcu_lc(j), ch);
    return true;
}

bool ff_vive_vcu_palette_bin(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_pred_mode_plt_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_map(uint64_t j, uint64_t map, uint64_t value)
{
    VVCLocalContext *lc = vcu_lc(j);
    VVCFrameContext *fc = lc->fc;
    uint8_t *const tables[] = { fc->tab.mmi, fc->tab.msf, fc->tab.skip, fc->tab.pcmf[LUMA], fc->tab.pcmf[CHROMA],
                                fc->tab.cpm[LUMA], fc->tab.cpm[CHROMA] };
    set_cb_tab(lc, tables[map], value);
    return true;
}

bool ff_vive_vcu_set_mode(uint64_t j, uint64_t mode)
{
    vcu_lc(j)->cu->pred_mode = mode;
    return true;
}

bool ff_vive_vcu_act(uint64_t j)
{
    VVCLocalContext *lc = vcu_lc(j);
    lc->cu->act_enabled_flag = ff_vvc_cu_act_enabled_flag(lc);
    return true;
}

bool ff_vive_vcu_palette(uint64_t j, uint64_t tree, uint64_t *r)
{
    *r = hls_palette_coding(vcu_lc(j), tree);
    return true;
}

bool ff_vive_vcu_luma(uint64_t j)
{
    intra_luma_pred_modes(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_chroma(uint64_t j)
{
    intra_chroma_pred_modes(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_intra_mv(uint64_t j, uint64_t palette, uint64_t ciip)
{
    const int prediction[] = { PF_INTRA, PF_PLT };
    ff_vvc_set_intra_mvf(vcu_lc(j), false, prediction[palette], ciip);
    return true;
}

bool ff_vive_vcu_inter(uint64_t j, uint64_t *r)
{
    *r = inter_data(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_motion(uint64_t j, uint64_t *ciip, uint64_t *merged)
{
    const CodingUnit *cu = vcu_lc(j)->cu;
    *ciip = cu->ciip_flag; *merged = cu->pu.general_merge_flag;
    return true;
}

bool ff_vive_vcu_coded(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_cu_coded_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_set_coded(uint64_t j, uint64_t v)
{
    vcu_lc(j)->cu->coded_flag = v;
    return true;
}

bool ff_vive_vcu_sbt_bin(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_sbt_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_quad(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_sbt_quad_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_horizontal(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_sbt_horizontal_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_position(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_sbt_pos_flag(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_set_sbt(uint64_t j, uint64_t v)
{
    vcu_lc(j)->cu->sbt_flag = v;
    return true;
}

bool ff_vive_vcu_set_axis(uint64_t j, uint64_t v)
{
    vcu_lc(j)->cu->sbt_horizontal_flag = v;
    return true;
}

bool ff_vive_vcu_set_position(uint64_t j, uint64_t v, uint64_t fourths)
{
    VVCLocalContext *lc = vcu_lc(j);
    lc->cu->sbt_pos_flag = v; lc->parse.sbt_num_fourths_tb0 = fourths;
    return true;
}

bool ff_vive_vcu_prepare(uint64_t j)
{
    VVCLocalContext *lc = vcu_lc(j);
    lc->parse.lfnst_dc_only = lc->parse.lfnst_zero_out_sig_coeff_flag = 1;
    lc->parse.mts_dc_only = lc->parse.mts_zero_out_sig_coeff_flag = 1;
    return true;
}

bool ff_vive_vcu_transform(uint64_t j, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t ch,
                           uint64_t *r)
{
    *r = hls_transform_tree(vcu_lc(j), x, y, w, h, ch);
    return true;
}

bool ff_vive_vcu_lfnst(uint64_t j)
{
    VVCLocalContext *lc = vcu_lc(j);
    lc->cu->lfnst_idx = lfnst_idx_decode(lc);
    return true;
}

bool ff_vive_vcu_mts(uint64_t j)
{
    VVCLocalContext *lc = vcu_lc(j);
    lc->cu->mts_idx = mts_idx_decode(lc);
    return true;
}

bool ff_vive_vcu_chroma_qp(uint64_t j)
{
    set_qp_c(vcu_lc(j));
    return true;
}

bool ff_vive_vcu_luma_qp(uint64_t j, uint64_t x, uint64_t y, uint64_t *r)
{
    *r = set_qp_y(vcu_lc(j), x, y, 0);
    return true;
}

bool ff_vive_vcu_skipped(uint64_t j, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t *r)
{
    *r = skipped_transform_tree(vcu_lc(j), x, y, w, h);
    return true;
}

bool ff_vive_vcu_completed(uint64_t j, uint64_t *model, uint64_t *sub, uint64_t *skip, uint64_t *by,
                           uint64_t *bc, uint64_t *head)
{
    const CodingUnit *cu = vcu_lc(j)->cu;
    *model = cu->pu.mi.motion_model_idc; *sub = cu->pu.merge_subblock_flag; *skip = cu->skip_flag;
    *by = cu->bdpcm_flag[LUMA]; *bc = cu->bdpcm_flag[CHROMA]; *head = (uintptr_t)cu->tus.head;
    return true;
}

bool ff_vive_vcu_tu(uint64_t t, uint64_t *next, uint64_t *n)
{
    const TransformUnit *tu = vcu_tu(t);
    *next = (uintptr_t)tu->next; *n = tu->nb_tbs;
    return true;
}

bool ff_vive_vcu_component(uint64_t t, uint64_t i, uint64_t *c)
{
    *c = vcu_tu(t)->tbs[i].c_idx;
    return true;
}

bool ff_vive_vcu_store_qp(uint64_t j, uint64_t t, uint64_t i)
{
    const TransformUnit *tu = vcu_tu(t);
    set_qp_c_tab(vcu_lc(j), tu, &tu->tbs[i]);
    return true;
}

static int hls_coding_unit(VVCLocalContext *lc, int x, int y, int w, int h,
                           int depth, const VVCTreeType tree, VVCModeType mode)
{
    uint64_t status;
    av_assert0(vive_vvc_ctu_coding_unit((uintptr_t)lc, x, y, w, h, depth, tree, mode,
                                        (uint64_t)AVERROR(ENOMEM), &status));
    return (int)(int64_t)status;
}
