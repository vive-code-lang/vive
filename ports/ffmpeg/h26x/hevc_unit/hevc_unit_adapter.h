/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC decoder. Copyright (c) 2012–2013 Guillaume Martres, Mickael Raulet,
 * Gildas Cocherel and Wassim Hamidouche.
 */
#include <vive_hevc_unit.h>
#include <vive_hevc_cross.h>

typedef struct FFViveTransformUnit {
    HEVCLocalContext *lc;
    const HEVCLayerContext *layer;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    const int *block_flags[2];
    int cb_x, cb_y, cb_log_size;
} FFViveTransformUnit;

static FFViveTransformUnit *unit(uint64_t job)
{
    return (FFViveTransformUnit *)(uintptr_t)job;
}

bool ff_vive_tu_format(uint64_t job, uint64_t *mode, uint64_t *format, uint64_t *hs, uint64_t *vs)
{
    FFViveTransformUnit *u = unit(job);
    *mode = u->lc->cu.pred_mode;
    *format = u->sps->chroma_format_idc;
    *hs = u->sps->hshift[1];
    *vs = u->sps->vshift[1];
    return true;
}

bool ff_vive_tu_flag(uint64_t job, uint64_t plane, uint64_t row, uint64_t *coded)
{
    *coded = unit(job)->block_flags[plane - 1][row] != 0;
    return true;
}

bool ff_vive_tu_qp_state(uint64_t job, uint64_t *enabled, uint64_t *coded, uint64_t *bias)
{
    FFViveTransformUnit *u = unit(job);
    *enabled = u->pps->cu_qp_delta_enabled_flag;
    *coded = u->lc->tu.is_cu_qp_delta_coded;
    *bias = u->sps->qp_bd_offset;
    return true;
}

bool ff_vive_tu_qp_abs(uint64_t job, uint64_t *value)
{
    *value = (int64_t)ff_hevc_cu_qp_delta_abs(unit(job)->lc);
    return true;
}

bool ff_vive_tu_qp_sign(uint64_t job, uint64_t *sign)
{
    *sign = ff_hevc_cu_qp_delta_sign_flag(unit(job)->lc);
    return true;
}

bool ff_vive_tu_qp_delta(uint64_t job, uint64_t delta)
{
    TransformUnit *tu = &unit(job)->lc->tu;
    tu->cu_qp_delta = (int64_t)delta;
    tu->is_cu_qp_delta_coded = 1;
    return true;
}

bool ff_vive_tu_qp_invalid(uint64_t job, uint64_t value, uint64_t lower, uint64_t upper)
{
    av_log(unit(job)->lc->parent->avctx, AV_LOG_ERROR,
           "The cu_qp_delta %d is outside the valid range [%d, %d].\n",
           (int)value, (int)lower, (int)upper);
    return true;
}

bool ff_vive_tu_qp_update(uint64_t job)
{
    FFViveTransformUnit *u = unit(job);
    ff_hevc_set_qPy(u->lc, u->layer, u->pps, u->cb_x, u->cb_y, u->cb_log_size);
    return true;
}

bool ff_vive_tu_chroma_qp_state(uint64_t job, uint64_t *enabled, uint64_t *bypass,
                                uint64_t *coded, uint64_t *last)
{
    FFViveTransformUnit *u = unit(job);
    *enabled = u->lc->parent->sh.cu_chroma_qp_offset_enabled_flag;
    *bypass = u->lc->cu.cu_transquant_bypass_flag;
    *coded = u->lc->tu.is_cu_chroma_qp_offset_coded;
    *last = u->pps->chroma_qp_offset_list_len_minus1;
    return true;
}

bool ff_vive_tu_chroma_qp_flag(uint64_t job, uint64_t *flag)
{
    *flag = ff_hevc_cu_chroma_qp_offset_flag(unit(job)->lc);
    return true;
}

bool ff_vive_tu_chroma_index(uint64_t job, uint64_t last, uint64_t *index)
{
    HEVCLocalContext *lc = unit(job)->lc;
    *index = ff_hevc_cu_chroma_qp_offset_idx(lc, last);
    av_log(lc->parent->avctx, AV_LOG_ERROR, "cu_chroma_qp_offset_idx not yet tested.\n");
    return true;
}

bool ff_vive_tu_chroma_offsets(uint64_t job, uint64_t index, uint64_t *cb, uint64_t *cr)
{
    const HEVCPPS *pps = unit(job)->pps;
    *cb = (int64_t)pps->cb_qp_offset_list[index];
    *cr = (int64_t)pps->cr_qp_offset_list[index];
    return true;
}

bool ff_vive_tu_store_offsets(uint64_t job, uint64_t cb, uint64_t cr)
{
    TransformUnit *tu = &unit(job)->lc->tu;
    tu->cu_qp_offset_cb = (int8_t)cb;
    tu->cu_qp_offset_cr = (int8_t)cr;
    tu->is_cu_chroma_qp_offset_coded = 1;
    return true;
}

bool ff_vive_tu_neighbours(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFViveTransformUnit *u = unit(job);
    ff_hevc_set_neighbour_available(u->lc, x, y, w, h, u->sps->log2_ctb_size);
    return true;
}

bool ff_vive_tu_intra(uint64_t job, uint64_t plane, uint64_t log_size, uint64_t x, uint64_t y)
{
    FFViveTransformUnit *u = unit(job);
    u->lc->parent->hpc.intra_pred[log_size - 2](u->lc, u->pps, x, y, plane);
    return true;
}

bool ff_vive_tu_residual(uint64_t job, uint64_t plane, uint64_t log_size, uint64_t x,
                         uint64_t y, uint64_t order)
{
    FFViveTransformUnit *u = unit(job);
    ff_hevc_hls_residual_coding(u->lc, u->pps, x, y, log_size, order, plane);
    return true;
}

bool ff_vive_tu_cross_flag(uint64_t job, uint64_t active)
{
    unit(job)->lc->tu.cross_pf = active;
    return true;
}

bool ff_vive_tu_cross(uint64_t job, uint64_t plane, uint64_t luma, uint64_t *active)
{
    FFViveTransformUnit *u = unit(job);
    av_assert0(vive_hevc_cross_begin((uintptr_t)u->lc, plane, u->pps->cross_component_prediction_enabled_flag,
                                    luma, u->lc->cu.pred_mode, MODE_INTER, u->lc->tu.chroma_mode_c, active));
    u->lc->tu.cross_pf = *active;
    return true;
}

bool ff_vive_tu_uncoded(uint64_t job, uint64_t plane, uint64_t log_size, uint64_t x, uint64_t y)
{
    FFViveTransformUnit *u = unit(job);
    HEVCLocalContext *lc = u->lc;
    const HEVCContext *s = lc->parent;
    const int stride = s->cur_frame->f->linesize[plane];
    uint64_t cells, offset, worker;
    av_assert0(vive_hevc_coefficient_layout(log_size, x, y, stride, u->sps->hshift[plane],
                                           u->sps->vshift[plane], u->sps->pixel_shift, &cells, &offset, &worker));
    int16_t *coeffs = (int16_t *)lc->edge_emu_buffer2;
    av_assert0(vive_hevc_cross_apply(lc->edge_emu_buffer, cells*sizeof(*coeffs), (uint8_t *)coeffs,
                                    cells*sizeof(*coeffs), lc->tu.res_scale_val, 0, HAVE_BIGENDIAN, plane));
    s->hevcdsp.add_residual[worker](s->cur_frame->f->data[plane] + (ptrdiff_t)offset, coeffs, stride);
    return true;
}

static int checked_transform_unit(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                                  const HEVCPPS *pps, const HEVCSPS *sps, int x, int y,
                                  int base_x, int base_y, int cb_x, int cb_y, int cb_log_size,
                                  int log_size, int block, int luma, int *cb, int *cr)
{
    FFViveTransformUnit u = { lc, layer, pps, sps, { cb, cr }, cb_x, cb_y, cb_log_size };
    uint64_t sy, sc;
    vive_hevc_transform_scans(lc->cu.pred_mode, log_size, lc->tu.intra_pred_mode,
                              lc->tu.intra_pred_mode_c, &sy, &sc);
    return vive_hevc_transform_unit((uintptr_t)&u, x, y, base_x, base_y, log_size, block,
                                    luma, sy, sc) ? 0 : AVERROR_INVALIDDATA;
}
