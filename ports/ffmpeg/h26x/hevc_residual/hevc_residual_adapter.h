/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/defs.h"
#ifdef VIVE_HEVC_RESIDUAL_LOCAL
#include VIVE_HEVC_RESIDUAL_LOCAL
#else
#include "hevc_residual.h"
#endif

typedef struct FFViveResidual {
    HEVCLocalContext *lc;
    const HEVCPPS *pps;
    int log_size, component;
    enum ScanType scan;
    int16_t *planes[2];
    int16_t line[32];
    int64_t levels[MAX_TB_SIZE*MAX_TB_SIZE];
    uint16_t positions[MAX_TB_SIZE*MAX_TB_SIZE];
    uint8_t errors[MAX_TB_SIZE*MAX_TB_SIZE];
} FFViveResidual;

static FFViveResidual *residual_job(uint64_t token)
{
    return (FFViveResidual *)(uintptr_t)token;
}

bool ff_vive_res_read(uint64_t token, uint64_t bank, uint64_t cells, uint64_t capacity, uint64_t end,
                      uint64_t intra, uint64_t mode, uint64_t *count, uint64_t *x, uint64_t *y,
                      uint64_t *skip, uint64_t *rdpcm, uint64_t *direction, uint64_t *diagnostics)
{
    FFViveResidual *b = residual_job(token);
    HEVCLocalContext *lc = b->lc;
    const HEVCPPS *pps = b->pps;
    const HEVCSPS *sps = pps->sps;
    CABACContext *cc = &lc->cc;
    uint64_t low, range, next;
    av_assert0(vive_hevc_residual_read(cc->bytestream, capacity, lc->cabac_state, sizeof(lc->cabac_state),
        lc->stat_coeff, sizeof(lc->stat_coeff), (uint8_t *)b->planes[bank], cells*sizeof(int16_t),
        (uint8_t *)b->levels, cells*sizeof(*b->levels), (uint8_t *)b->positions, cells*sizeof(*b->positions),
        b->errors, cells, (unsigned)cc->low, cc->range, end, UNCHECKED_BITSTREAM_READER,
        TRANSFORM_SKIP_FLAG_OFFSET, b->log_size, b->component, b->scan, HAVE_BIGENDIAN,
        lc->cu.cu_transquant_bypass_flag, intra, mode, pps->transform_skip_enabled_flag,
        pps->log2_max_transform_skip_block_size, sps->explicit_rdpcm_enabled, sps->implicit_rdpcm_enabled,
        sps->transform_skip_context_enabled, sps->persistent_rice_adaptation_enabled, pps->sign_data_hiding_flag,
        &low, &range, &next, count, x, y, skip, rdpcm, direction, diagnostics));
    cc->low = low;
    cc->range = range;
    cc->bytestream += next;
    return true;
}

bool ff_vive_res_error(uint64_t token, uint64_t index)
{
    FFViveResidual *b = residual_job(token);
    av_log(b->lc->logctx, AV_LOG_ERROR, "CABAC_MAX_BIN : %d\n", b->errors[index]);
    return true;
}

bool ff_vive_res_quant(uint64_t token, uint64_t bank, uint64_t cells, uint64_t count, uint64_t matrix,
                       uint64_t pps_offset, uint64_t slice_offset, uint64_t cu_offset,
                       uint64_t intra, uint64_t skip)
{
    FFViveResidual *b = residual_job(token);
    const HEVCSPS *sps = b->pps->sps;
    const ScalingList *lists[] = { &sps->scaling_list, &b->pps->scaling_list };
    const ScalingList *sl = lists[matrix];
    uint64_t scale, shift, slot;
    av_assert0(vive_hevc_quant_plan(sps->bit_depth, b->log_size, sps->chroma_format_idc, b->component,
        b->lc->qp_y, sps->qp_bd_offset, pps_offset, slice_offset, cu_offset, sps->scaling_list_enabled,
        skip, intra, b->lc->cu.cu_transquant_bypass_flag, &scale, &shift, &slot));
    return vive_hevc_quant_scatter((const uint8_t *)b->levels, count*sizeof(*b->levels),
        (const uint8_t *)b->positions, count*sizeof(*b->positions), (const uint8_t *)sl->sl, sizeof(sl->sl),
        (const uint8_t *)sl->sl_dc, sizeof(sl->sl_dc), (uint8_t *)b->planes[bank], cells*sizeof(int16_t),
        b->log_size, scale, shift, slot, HAVE_BIGENDIAN);
}

bool ff_vive_res_transform(uint64_t token, uint64_t bank, uint64_t cells, uint64_t intra, uint64_t mode,
                           uint64_t skip, uint64_t rdpcm, uint64_t dir, uint64_t x, uint64_t y)
{
    FFViveResidual *b = residual_job(token);
    const HEVCSPS *sps = b->pps->sps;
    return vive_hevc_residual_transform((uint8_t *)b->planes[bank], cells*sizeof(int16_t),
        (uint8_t *)b->line, sizeof(b->line), b->log_size, sps->bit_depth, HAVE_BIGENDIAN, b->component,
        b->lc->cu.cu_transquant_bypass_flag, intra, mode, skip, rdpcm, dir,
        sps->implicit_rdpcm_enabled, sps->transform_skip_rotation_enabled, x, y);
}

bool ff_vive_res_cross(uint64_t token, uint64_t cells, uint64_t component)
{
    FFViveResidual *b = residual_job(token);
    size_t bytes = cells*sizeof(int16_t);
    return vive_hevc_cross_apply((uint8_t *)b->planes[0], bytes, (uint8_t *)b->planes[1], bytes,
                                 b->lc->tu.res_scale_val, 1, HAVE_BIGENDIAN, component);
}

bool ff_vive_res_add(uint64_t token, uint64_t bank, uint64_t worker, uint64_t offset)
{
    FFViveResidual *b = residual_job(token);
    const HEVCContext *s = b->lc->parent;
    AVFrame *frame = s->cur_frame->f;
    s->hevcdsp.add_residual[worker](frame->data[b->component] + (ptrdiff_t)offset,
                                   b->planes[bank], frame->linesize[b->component]);
    return true;
}

static void checked_hevc_residual(HEVCLocalContext *lc, const HEVCPPS *pps,
                                  int x, int y, int log_size, enum ScanType scan, int component)
{
    const HEVCContext *s = lc->parent;
    const HEVCSPS *sps = pps->sps;
    FFViveResidual b;
    b.lc = lc;
    b.pps = pps;
    b.log_size = log_size;
    b.component = component;
    b.scan = scan;
    b.planes[0] = (int16_t *)lc->edge_emu_buffer;
    b.planes[1] = (int16_t *)lc->edge_emu_buffer2;
    av_assert0(vive_hevc_residual_block((uintptr_t)&b, log_size, component, x, y,
        s->cur_frame->f->linesize[component], sps->hshift[component], sps->vshift[component], sps->pixel_shift,
        lc->cu.pred_mode, MODE_INTRA, lc->tu.intra_pred_mode, lc->tu.intra_pred_mode_c,
        lc->cc.bytestream_end - lc->cc.bytestream, AV_INPUT_BUFFER_PADDING_SIZE,
        pps->scaling_list_data_present_flag, pps->cb_qp_offset, pps->cr_qp_offset,
        s->sh.slice_cb_qp_offset, s->sh.slice_cr_qp_offset, lc->tu.cu_qp_offset_cb,
        lc->tu.cu_qp_offset_cr, lc->tu.cross_pf));
}
