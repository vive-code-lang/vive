/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu_transform.h"

static VVCLocalContext *vctt_lc(uint64_t h) { return (VVCLocalContext *)(uintptr_t)h; }
static VVCFrameContext *vctt_fc(uint64_t h) { return (VVCFrameContext *)(uintptr_t)h; }
static CodingUnit *vctt_cu(uint64_t h) { return (CodingUnit *)(uintptr_t)h; }
static TransformUnit *vctt_tu(uint64_t h) { return (TransformUnit *)(uintptr_t)h; }
static TransformBlock *vctt_tb(uint64_t h) { return (TransformBlock *)(uintptr_t)h; }

bool ff_vive_vctt_alloc(uint64_t f, uint64_t *handle)
{
    *handle = (uintptr_t)av_refstruct_pool_get(vctt_fc(f)->tu_pool);
    return true;
}

bool ff_vive_vctt_tail(uint64_t c, uint64_t *tail)
{
    *tail = (uintptr_t)vctt_cu(c)->tus.tail;
    return true;
}

bool ff_vive_vctt_next(uint64_t tail, uint64_t next)
{
    vctt_tu(tail)->next = vctt_tu(next);
    return true;
}

bool ff_vive_vctt_head(uint64_t c, uint64_t u)
{
    vctt_cu(c)->tus.head = vctt_tu(u);
    return true;
}

bool ff_vive_vctt_setup(uint64_t c, uint64_t u, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    TransformUnit *tu = vctt_tu(u);
    tu->next = NULL; vctt_cu(c)->tus.tail = tu;
    tu->x0 = x; tu->y0 = y; tu->width = w; tu->height = h;
    tu->joint_cbcr_residual_flag = 0;
    memset(tu->coded_flag, 0, sizeof(tu->coded_flag));
    tu->avail[LUMA] = tu->avail[CHROMA] = false;
    tu->nb_tbs = 0;
    return true;
}

bool ff_vive_vctt_block(uint64_t j, uint64_t u, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                        uint64_t lw, uint64_t lh, uint64_t c, uint64_t size, uint64_t ch,
                        uint64_t *handle)
{
    VVCLocalContext *lc = vctt_lc(j);
    TransformUnit *tu = vctt_tu(u);
    TransformBlock *tb = &tu->tbs[tu->nb_tbs++];
    tb->has_coeffs = 0;
    tb->x0 = x; tb->y0 = y; tb->tb_width = w; tb->tb_height = h;
    tb->log2_tb_width = lw; tb->log2_tb_height = lh;
    tb->max_scan_x = tb->max_scan_y = tb->min_scan_x = tb->min_scan_y = 0;
    tb->c_idx = c; tb->ts = 0;
    tb->coeffs = lc->coeffs; lc->coeffs += size;
    tu->avail[ch] = true;
    *handle = (uintptr_t)tb;
    return true;
}

bool ff_vive_vctt_tree(uint64_t j, uint64_t *f, uint64_t *c, uint64_t *tree, uint64_t *format,
                       uint64_t *hs, uint64_t *vs, uint64_t *limit, uint64_t *split, uint64_t *parts,
                       uint64_t *sbt)
{
    const VVCLocalContext *lc = vctt_lc(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    const CodingUnit *cu = lc->cu;
    *f = (uintptr_t)lc->fc; *c = (uintptr_t)cu;
    *tree = cu->tree_type; *format = sps->r->sps_chroma_format_idc;
    *hs = sps->hshift[CHROMA]; *vs = sps->vshift[CHROMA];
    *limit = sps->max_tb_size_y; *split = cu->isp_split_type;
    *parts = cu->num_intra_subpartitions; *sbt = cu->sbt_flag;
    return true;
}

bool ff_vive_vctt_sbt(uint64_t j, uint64_t *horizontal, uint64_t *fourths, uint64_t *pos)
{
    const VVCLocalContext *lc = vctt_lc(j);
    *horizontal = lc->cu->sbt_horizontal_flag; *fourths = lc->parse.sbt_num_fourths_tb0;
    *pos = lc->cu->sbt_pos_flag;
    return true;
}

bool ff_vive_vctt_unit(uint64_t j, uint64_t *mode, uint64_t *w, uint64_t *h, uint64_t *act,
                       uint64_t *joint, uint64_t *skip, uint64_t *max_ts)
{
    const VVCLocalContext *lc = vctt_lc(j);
    const VVCSPS *sps = lc->fc->ps.sps;
    *mode = lc->cu->pred_mode; *w = lc->cu->cb_width; *h = lc->cu->cb_height;
    *act = lc->cu->act_enabled_flag;
    *joint = sps->r->sps_joint_cbcr_enabled_flag;
    *skip = sps->r->sps_transform_skip_enabled_flag; *max_ts = sps->max_ts_size;
    return true;
}

bool ff_vive_vctt_qp_state(uint64_t j, uint64_t *enabled_y, uint64_t *done_y, uint64_t *enabled_c,
                           uint64_t *done_c, uint64_t *last)
{
    const VVCLocalContext *lc = vctt_lc(j);
    const VVCPPS *pps = lc->fc->ps.pps;
    *enabled_y = pps->r->pps_cu_qp_delta_enabled_flag; *done_y = lc->parse.is_cu_qp_delta_coded;
    *enabled_c = lc->sc->sh.r->sh_cu_chroma_qp_offset_enabled_flag; *done_c = lc->parse.is_cu_chroma_qp_offset_coded;
    *last = pps->r->pps_chroma_qp_offset_list_len_minus1;
    return true;
}

bool ff_vive_vctt_cu_pos(uint64_t j, uint64_t x, uint64_t y, uint64_t ch, uint64_t *cx, uint64_t *cy,
                         uint64_t *w, uint64_t *h)
{
    const VVCFrameContext *fc = vctt_lc(j)->fc;
    const int log = fc->ps.sps->min_cb_log2_size_y;
    const int i = (x >> log) + (y >> log) * fc->ps.pps->min_cb_width;
    *cx = fc->tab.cb_pos_x[ch][i]; *cy = fc->tab.cb_pos_y[ch][i];
    *w = fc->tab.cb_width[ch][i]; *h = fc->tab.cb_height[ch][i];
    return true;
}

bool ff_vive_vctt_clear_offsets(uint64_t j)
{
    VVCLocalContext *lc = vctt_lc(j);
    memset(lc->parse.chroma_qp_offset, 0, sizeof(lc->parse.chroma_qp_offset));
    lc->parse.is_cu_chroma_qp_offset_coded = 1;
    return true;
}

bool ff_vive_vctt_pick_offsets(uint64_t j, uint64_t i)
{
    VVCLocalContext *lc = vctt_lc(j);
    const int8_t *list = lc->fc->ps.pps->chroma_qp_offset_list[i];
    lc->parse.chroma_qp_offset[0] = list[0];
    lc->parse.chroma_qp_offset[1] = list[1];
    lc->parse.chroma_qp_offset[2] = list[2];
    lc->parse.is_cu_chroma_qp_offset_coded = 1;
    return true;
}

bool ff_vive_vctt_block_state(uint64_t j, uint64_t u, uint64_t i, uint64_t *handle, uint64_t *c,
                              uint64_t *w, uint64_t *h, uint64_t *bdpcm, uint64_t *coded)
{
    TransformUnit *tu = vctt_tu(u);
    TransformBlock *tb = &tu->tbs[i];
    *handle = (uintptr_t)tb; *c = tb->c_idx; *w = tb->tb_width; *h = tb->tb_height;
    *bdpcm = vctt_lc(j)->cu->bdpcm_flag[tb->c_idx]; *coded = tu->coded_flag[tb->c_idx];
    return true;
}

bool ff_vive_vctt_infer(uint64_t j, uint64_t v)
{
    vctt_lc(j)->parse.infer_tu_cbf_luma = v;
    return true;
}

bool ff_vive_vctt_get_infer(uint64_t j, uint64_t *v)
{
    *v = vctt_lc(j)->parse.infer_tu_cbf_luma;
    return true;
}

bool ff_vive_vctt_cb(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_tu_cb_coded_flag(vctt_lc(j));
    return true;
}

bool ff_vive_vctt_cr(uint64_t j, uint64_t cb, uint64_t *v)
{
    *v = ff_vvc_tu_cr_coded_flag(vctt_lc(j), cb);
    return true;
}

bool ff_vive_vctt_y(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_tu_y_coded_flag(vctt_lc(j));
    return true;
}

bool ff_vive_vctt_cbf(uint64_t u, uint64_t c, uint64_t v)
{
    vctt_tu(u)->coded_flag[c] = v;
    return true;
}

bool ff_vive_vctt_qp_y(uint64_t j, uint64_t x, uint64_t y, uint64_t d, uint64_t *r)
{
    *r = set_qp_y(vctt_lc(j), x, y, d);
    return true;
}

bool ff_vive_vctt_offset(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_cu_chroma_qp_offset_flag(vctt_lc(j));
    return true;
}

bool ff_vive_vctt_offset_index(uint64_t j, uint64_t *v)
{
    *v = ff_vvc_cu_chroma_qp_offset_idx(vctt_lc(j));
    return true;
}

bool ff_vive_vctt_read_joint(uint64_t j, uint64_t cb, uint64_t cr, uint64_t *v)
{
    *v = ff_vvc_tu_joint_cbcr_residual_flag(vctt_lc(j), cb, cr);
    return true;
}

bool ff_vive_vctt_joint(uint64_t u, uint64_t v)
{
    vctt_tu(u)->joint_cbcr_residual_flag = v;
    return true;
}

bool ff_vive_vctt_count(uint64_t u, uint64_t *n)
{
    *n = vctt_tu(u)->nb_tbs;
    return true;
}

bool ff_vive_vctt_coeffs(uint64_t tb, uint64_t v)
{
    vctt_tb(tb)->has_coeffs = v;
    return true;
}

bool ff_vive_vctt_ts(uint64_t tb, uint64_t v)
{
    vctt_tb(tb)->ts = v;
    return true;
}

bool ff_vive_vctt_read_ts(uint64_t j, uint64_t c, uint64_t *v)
{
    *v = ff_vvc_transform_skip_flag(vctt_lc(j), c);
    return true;
}

bool ff_vive_vctt_residual(uint64_t j, uint64_t tb, uint64_t *r)
{
    *r = ff_vvc_residual_coding(vctt_lc(j), vctt_tb(tb));
    return true;
}

bool ff_vive_vctt_store_cbf(uint64_t j, uint64_t tb, uint64_t v)
{
    VVCFrameContext *fc = vctt_lc(j)->fc;
    set_tb_tab(fc->tab.tu_coded_flag[vctt_tb(tb)->c_idx], v, fc, vctt_tb(tb));
    return true;
}

bool ff_vive_vctt_store_joint(uint64_t j, uint64_t tb, uint64_t v)
{
    VVCFrameContext *fc = vctt_lc(j)->fc;
    set_tb_tab(fc->tab.tu_joint_cbcr_residual_flag, v, fc, vctt_tb(tb));
    return true;
}

bool ff_vive_vctt_clear(uint64_t tb, uint64_t n)
{
    memset(vctt_tb(tb)->coeffs, 0, n * sizeof(*vctt_tb(tb)->coeffs));
    return true;
}

bool ff_vive_vctt_size(uint64_t f, uint64_t tb)
{
    set_tb_size(vctt_fc(f), vctt_tb(tb));
    return true;
}
static TransformUnit *add_tu(VVCFrameContext *fc, CodingUnit *cu, int x, int y, int w, int h)
{
    uint64_t tu;
    av_assert0(vive_vvc_ctu_add_tu((uintptr_t)fc, (uintptr_t)cu, x, y, w, h, &tu));
    return vctt_tu(tu);
}

static TransformBlock *add_tb(TransformUnit *tu, VVCLocalContext *lc, int x, int y, int w, int h, int c)
{
    uint64_t tb;
    av_assert0(vive_vvc_ctu_add_tb((uintptr_t)lc, (uintptr_t)tu, x, y, w, h, c, &tb));
    return vctt_tb(tb);
}

static void chroma_qp_offset_decode(VVCLocalContext *lc, const int large, const int chroma)
{
    av_assert0(vive_vvc_ctu_chroma_offsets((uintptr_t)lc, large, chroma));
}

static int hls_transform_tree(VVCLocalContext *lc, int x, int y, int w, int h, int c)
{
    uint64_t status;
    av_assert0(vive_vvc_ctu_transform((uintptr_t)lc, x, y, w, h, c, 0, (uint64_t)AVERROR_INVALIDDATA, &status));
    return (int)(int64_t)status;
}

static int skipped_transform_tree(VVCLocalContext *lc, int x, int y, int w, int h)
{
    uint64_t status;
    av_assert0(vive_vvc_ctu_transform((uintptr_t)lc, x, y, w, h, 0, 1, (uint64_t)AVERROR_INVALIDDATA, &status));
    return (int)(int64_t)status;
}

static int vctt_isp_parts(enum IspType split, int w, int h)
{
    uint64_t count;
    av_assert0(vive_vvc_ctu_isp_parts(split, w, h, &count));
    return count;
}
