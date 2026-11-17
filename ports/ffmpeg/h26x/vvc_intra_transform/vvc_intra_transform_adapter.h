/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_VVC_INTRA_TRANSFORM_LOCAL
#include VIVE_VVC_INTRA_TRANSFORM_LOCAL
#else
#include "vvc_intra_transform.h"
#endif

typedef struct FFViveVvcTransform {
    VVCLocalContext *lc;
    const TransformUnit *tu;
    TransformBlock *blocks;
    int lfnst_in[16], lfnst_out[48];
} FFViveVvcTransform;

static inline FFViveVvcTransform *ff_vive_it_job(uint64_t token)
{
    return (FFViveVvcTransform *)(uintptr_t)token;
}

static inline TransformBlock *ff_vive_it_block(uint64_t token, uint64_t index)
{
    return &ff_vive_it_job(token)->blocks[index];
}

#include "quant_adapter.h"

bool ff_vive_it_info(uint64_t token, uint64_t i, uint64_t *component, uint64_t *coded)
{
    const TransformBlock *b = ff_vive_it_block(token, i);
    *component = b->c_idx;
    *coded = b->has_coeffs;
    return true;
}

bool ff_vive_it_state(uint64_t token, uint64_t i, uint64_t *skip, uint64_t *w, uint64_t *h,
                      uint64_t *mx, uint64_t *my, uint64_t *bdpcm, uint64_t *lfnst)
{
    const TransformBlock *b = ff_vive_it_block(token, i);
    const CodingUnit *cu = ff_vive_it_job(token)->lc->cu;
    *skip = b->ts;
    *w = b->tb_width;
    *h = b->tb_height;
    *mx = b->max_scan_x;
    *my = b->max_scan_y;
    *bdpcm = cu->bdpcm_flag[b->c_idx];
    *lfnst = cu->apply_lfnst_flag[b->c_idx];
    return true;
}

bool ff_vive_it_modes(uint64_t token, uint64_t *isp, uint64_t *lfnst, uint64_t *sbt, uint64_t *horizontal,
                      uint64_t *position, uint64_t *mip, uint64_t *pred, uint64_t *mts,
                      uint64_t *luma_mode, uint64_t *chroma_mode)
{
    const CodingUnit *cu = ff_vive_it_job(token)->lc->cu;
    *isp = cu->isp_split_type;
    *lfnst = cu->lfnst_idx;
    *sbt = cu->sbt_flag;
    *horizontal = cu->sbt_horizontal_flag;
    *position = cu->sbt_pos_flag;
    *mip = cu->intra_mip_flag;
    *pred = cu->pred_mode;
    *mts = cu->mts_idx;
    *luma_mode = cu->intra_pred_mode_y;
    *chroma_mode = cu->intra_pred_mode_c;
    return true;
}

bool ff_vive_it_mts(uint64_t token, uint64_t *enabled, uint64_t *explicit_intra)
{
    const VVCSPS *sps = ff_vive_it_job(token)->lc->fc->ps.sps;
    *enabled = sps->r->sps_mts_enabled_flag;
    *explicit_intra = sps->r->sps_explicit_mts_intra_enabled_flag;
    return true;
}

bool ff_vive_it_use_lmcs(uint64_t token, uint64_t *enabled)
{
    *enabled = ff_vive_it_job(token)->lc->sc->sh.r->sh_lmcs_used_flag;
    return true;
}

bool ff_vive_it_chroma(uint64_t token, uint64_t *scale, uint64_t *sign)
{
    const VVCFrameContext *fc = ff_vive_it_job(token)->lc->fc;
    *scale = fc->ps.ph.r->ph_chroma_residual_scale_flag;
    *sign = fc->ps.ph.r->ph_joint_cbcr_sign_flag;
    return true;
}

bool ff_vive_it_bdpcm(uint64_t token, uint64_t index, uint64_t vertical)
{
    TransformBlock *b = ff_vive_it_block(token, index);
    const VVCFrameContext *fc = ff_vive_it_job(token)->lc->fc;
    fc->vvcdsp.itx.transform_bdpcm(b->coeffs, b->tb_width, b->tb_height, vertical, fc->ps.sps->log2_transform_range);
    return true;
}

bool ff_vive_it_scan(uint64_t token, uint64_t index, uint64_t x, uint64_t y)
{
    TransformBlock *b = ff_vive_it_block(token, index);
    b->max_scan_x = x;
    b->max_scan_y = y;
    return true;
}

bool ff_vive_it_transform(uint64_t token, uint64_t index, uint64_t hor, uint64_t vert, uint64_t dct)
{
    TransformBlock *b = ff_vive_it_block(token, index);
    const VVCSPS *sps = ff_vive_it_job(token)->lc->fc->ps.sps;
    return vive_vvc_it_inverse(token, (uint8_t *)b->coeffs, (size_t)b->tb_width*b->tb_height*sizeof(*b->coeffs),
                              b->tb_width, b->tb_height, b->log2_tb_width, b->log2_tb_height, b->max_scan_x,
                              b->max_scan_y, hor, vert, dct, sps->log2_transform_range, sps->bit_depth, HAVE_BIGENDIAN);
}

bool ff_vive_it_line(uint64_t token, uint8_t *coeffs, size_t bytes, uint64_t kind, uint64_t slot,
                     uint64_t first, uint64_t stride, uint64_t nonzero)
{
    ff_vive_it_job(token)->lc->fc->vvcdsp.itx.itx[kind][slot]((int *)coeffs+first, stride, nonzero);
    return true;
}

bool ff_vive_it_joint(uint64_t token, uint64_t first, uint64_t second, uint64_t w, uint64_t h,
                      uint64_t sign, uint64_t shift)
{
    FFViveVvcTransform *t = ff_vive_it_job(token);
    t->lc->fc->vvcdsp.itx.pred_residual_joint(t->blocks[second].coeffs, t->blocks[first].coeffs,
                                              w, h, (int32_t)sign, shift);
    return true;
}

bool ff_vive_it_lmcs(uint64_t token, uint64_t index, uint64_t w, uint64_t h)
{
    FFViveVvcTransform *t = ff_vive_it_job(token);
    t->lc->fc->vvcdsp.intra.lmcs_scale_chroma(t->lc, t->blocks[index].coeffs, w, h, t->lc->cu->x0, t->lc->cu->y0);
    return true;
}

bool ff_vive_it_act(uint64_t token)
{
    FFViveVvcTransform *t = ff_vive_it_job(token);
    TransformBlock *b = t->blocks;
    t->lc->fc->vvcdsp.itx.adaptive_color_transform(b[LUMA].coeffs, b[CB].coeffs, b[CR].coeffs,
                                                   b[LUMA].tb_width, b[LUMA].tb_height);
    return true;
}

bool ff_vive_it_plane(uint64_t token, uint64_t index, uint64_t *x, uint64_t *y, uint64_t *hs,
                      uint64_t *vs, uint64_t *pixel_shift, uint64_t *stride)
{
    TransformBlock *b = ff_vive_it_block(token, index);
    const VVCFrameContext *fc = ff_vive_it_job(token)->lc->fc;
    *x = b->x0;
    *y = b->y0;
    *hs = fc->ps.sps->hshift[b->c_idx];
    *vs = fc->ps.sps->vshift[b->c_idx];
    *pixel_shift = fc->ps.sps->pixel_shift;
    *stride = fc->frame->linesize[b->c_idx];
    return true;
}

bool ff_vive_it_add(uint64_t token, uint64_t index, uint64_t offset)
{
    TransformBlock *b = ff_vive_it_block(token, index);
    const VVCFrameContext *fc = ff_vive_it_job(token)->lc->fc;
    fc->vvcdsp.itx.add_residual(fc->frame->data[b->c_idx]+(ptrdiff_t)offset, b->coeffs, b->tb_width,
                                b->tb_height, fc->frame->linesize[b->c_idx]);
    return true;
}

static void checked_vvc_itransform(VVCLocalContext *lc, TransformUnit *tu, int target)
{
    FFViveVvcTransform t;
    t.lc = lc;
    t.tu = tu;
    t.blocks = tu->tbs;
    av_assert0(vive_vvc_it_unit((uintptr_t)&t, target, tu->nb_tbs, lc->cu->act_enabled_flag,
                              tu->joint_cbcr_residual_flag, tu->coded_flag[CB], tu->coded_flag[CR],
                              tu->tbs[0].c_idx, VVC_DCT2, VVC_DST7, VVC_DCT8, ISP_NO_SPLIT, MODE_INTRA, INTRA_VERT));
}

static void derive_qp(const VVCLocalContext *lc, const TransformUnit *tu, TransformBlock *tb)
{
    FFViveVvcTransform t;
    t.lc = (VVCLocalContext *)lc;
    t.tu = tu;
    t.blocks = tb;
    av_assert0(vive_vvc_it_qp((uintptr_t)&t, 0));
}
