/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VVC field access and the registered low-frequency transform. */
#include "libavcodec/vvc/data.h"
#include "libavcodec/vvc/intra.h"
#include "libavcodec/vvc/itx_1d.h"

bool ff_vive_it_q_shape(uint64_t job, uint64_t block, uint64_t *component, uint64_t *skip,
                        uint64_t *log_w, uint64_t *log_h)
{
    const TransformBlock *tb = ff_vive_it_block(job, block);
    *component = tb->c_idx;
    *skip = tb->ts;
    *log_w = tb->log2_tb_width;
    *log_h = tb->log2_tb_height;
    return true;
}

bool ff_vive_it_q_unit(uint64_t job, uint64_t *joint, uint64_t *cb, uint64_t *cr, uint64_t *act)
{
    const FFViveVvcTransform *t = ff_vive_it_job(job);
    *joint = t->tu->joint_cbcr_residual_flag;
    *cb = t->tu->coded_flag[CB];
    *cr = t->tu->coded_flag[CR];
    *act = t->lc->cu->act_enabled_flag;
    return true;
}

bool ff_vive_it_q_depth(uint64_t job, uint64_t *depth, uint64_t *bd_qp, uint64_t *min_ts,
                        uint64_t *bits, uint64_t *dep)
{
    const VVCLocalContext *lc = ff_vive_it_job(job)->lc;
    const VVCSPS *sps = lc->fc->ps.sps;
    *depth = sps->bit_depth;
    *bd_qp = sps->qp_bd_offset;
    *min_ts = sps->r->sps_min_qp_prime_ts;
    *bits = sps->log2_transform_range;
    *dep = lc->sc->sh.r->sh_dep_quant_used_flag;
    return true;
}

bool ff_vive_it_q_base(uint64_t job, uint64_t component, uint64_t *qp)
{
    *qp = ff_vive_it_job(job)->lc->cu->qp[component];
    return true;
}

bool ff_vive_it_q_save(uint64_t job, uint64_t block, uint64_t qp, uint64_t rect,
                       uint64_t shift, uint64_t offset)
{
    TransformBlock *tb = ff_vive_it_block(job, block);
    tb->qp = qp;
    tb->rect_non_ts_flag = rect;
    tb->bd_shift = shift;
    tb->bd_offset = offset;
    return true;
}

bool ff_vive_it_q_lists(uint64_t job, uint64_t block, uint64_t *enabled, uint64_t *disable_lfnst,
                        uint64_t *apply_lfnst, uint64_t *disable_act, uint64_t *designated,
                        uint64_t *present, uint64_t *pred)
{
    const VVCLocalContext *lc = ff_vive_it_job(job)->lc;
    const H266RawSPS *sps = lc->fc->ps.sps->r;
    *enabled = lc->sc->sh.r->sh_explicit_scaling_list_used_flag;
    *disable_lfnst = sps->sps_scaling_matrix_for_lfnst_disabled_flag;
    *apply_lfnst = lc->cu->apply_lfnst_flag[ff_vive_it_block(job, block)->c_idx];
    *disable_act = sps->sps_scaling_matrix_for_alternative_colour_space_disabled_flag;
    *designated = sps->sps_scaling_matrix_designated_colour_space_flag;
    *present = lc->fc->ps.sl != NULL;
    *pred = lc->cu->pred_mode;
    return true;
}

bool ff_vive_it_q_warn(uint64_t job)
{
    const VVCFrameContext *fc = ff_vive_it_job(job)->lc->fc;
    av_log(fc->log_ctx, AV_LOG_WARNING, "bug: no scaling list aps, id = %d", fc->ps.ph.r->ph_scaling_list_aps_id);
    return true;
}

static bool vvc_scale_scan(TransformBlock *tb, const uint8_t *matrix, size_t count,
                           uint64_t matrix_size, uint64_t use_dc, uint64_t dc,
                           uint64_t scale, uint64_t shift, uint64_t offset, uint64_t bits)
{
    return vive_vvc_it_scale_scan((uint8_t *)tb->coeffs, (size_t)tb->tb_width * tb->tb_height * sizeof(*tb->coeffs),
                                  matrix, count, dc, use_dc, bits, scale, shift, offset,
                                  tb->log2_tb_width, tb->log2_tb_height, matrix_size,
                                  tb->min_scan_x, tb->min_scan_y, tb->max_scan_x, tb->max_scan_y, HAVE_BIGENDIAN);
}

bool ff_vive_it_q_default(uint64_t job, uint64_t block, uint64_t scale, uint64_t shift, uint64_t offset, uint64_t bits)
{
    return vvc_scale_scan(ff_vive_it_block(job, block), ff_vvc_default_scale_m, sizeof(ff_vvc_default_scale_m),
                          0, 0, 0, scale, shift, offset, bits);
}

bool ff_vive_it_q_matrix(uint64_t job, uint64_t block, uint64_t id, uint64_t size, uint64_t use_dc, uint64_t dc,
                         uint64_t scale, uint64_t shift, uint64_t offset, uint64_t bits)
{
    const VVCScalingList *sl = ff_vive_it_job(job)->lc->fc->ps.sl;
    return vvc_scale_scan(ff_vive_it_block(job, block), sl->scaling_matrix_rec[id], sizeof(sl->scaling_matrix_rec[id]),
                          size, use_dc, dc, scale, shift, offset, bits);
}

bool ff_vive_it_q_dc(uint64_t job, uint64_t index, uint64_t *value)
{
    *value = ff_vive_it_job(job)->lc->fc->ps.sl->scaling_matrix_dc_rec[index];
    return true;
}

bool ff_vive_it_l_block(uint64_t job, uint64_t block, uint64_t *x, uint64_t *y,
                        uint64_t *w, uint64_t *h, uint64_t *component)
{
    const TransformBlock *tb = ff_vive_it_block(job, block);
    *x = tb->x0;
    *y = tb->y0;
    *w = tb->tb_width;
    *h = tb->tb_height;
    *component = tb->c_idx;
    return true;
}

bool ff_vive_it_l_grid(uint64_t job, uint64_t *log_cb, uint64_t *hshift, uint64_t *vshift,
                       uint64_t *stride, uint64_t *luma, uint64_t *chroma)
{
    const VVCLocalContext *lc = ff_vive_it_job(job)->lc;
    const VVCSPS *sps = lc->fc->ps.sps;
    *log_cb = sps->min_cb_log2_size_y;
    *hshift = sps->hshift[1];
    *vshift = sps->vshift[1];
    *stride = lc->fc->ps.pps->min_cb_width;
    *luma = lc->cu->intra_pred_mode_y;
    *chroma = lc->cu->intra_pred_mode_c;
    return true;
}

bool ff_vive_it_l_mip(uint64_t job, uint64_t cell, uint64_t *value)
{
    *value = ff_vive_it_job(job)->lc->fc->tab.imf[cell];
    return true;
}

bool ff_vive_it_l_prediction(uint64_t job, uint64_t cell, uint64_t *value)
{
    *value = ff_vive_it_job(job)->lc->fc->tab.cpm[0][cell];
    return true;
}

bool ff_vive_it_l_intra(uint64_t job, uint64_t cell, uint64_t *value)
{
    *value = ff_vive_it_job(job)->lc->fc->tab.ipm[cell];
    return true;
}

bool ff_vive_it_l_wide(uint64_t job, uint64_t block, uint64_t pred, uint64_t *mapped)
{
    const TransformBlock *tb = ff_vive_it_block(job, block);
    *mapped = ff_vvc_wide_angle_mode_mapping(ff_vive_it_job(job)->lc->cu, tb->tb_width,
                                            tb->tb_height, tb->c_idx, (int)pred);
    return true;
}

bool ff_vive_it_l_gather(uint64_t job, uint64_t block, uint64_t input, uint64_t at)
{
    ff_vive_it_job(job)->lfnst_in[input] = ff_vive_it_block(job, block)->coeffs[at];
    return true;
}

bool ff_vive_it_l_inverse(uint64_t job, uint64_t inputs, uint64_t outputs, uint64_t mode)
{
    FFViveVvcTransform *t = ff_vive_it_job(job);
    ff_vvc_inv_lfnst_1d(t->lfnst_out, t->lfnst_in, inputs, outputs, (int)mode,
                       t->lc->cu->lfnst_idx, t->lc->fc->ps.sps->log2_transform_range);
    return true;
}

bool ff_vive_it_l_scatter(uint64_t job, uint64_t block, uint64_t output, uint64_t at)
{
    ff_vive_it_block(job, block)->coeffs[at] = ff_vive_it_job(job)->lfnst_out[output];
    return true;
}
