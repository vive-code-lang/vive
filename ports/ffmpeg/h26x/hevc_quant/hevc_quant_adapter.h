/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_quant.h>

typedef struct FFViveHEVCQuant {
    uint64_t scale, shift, slot;
    const ScalingList *matrices;
} FFViveHEVCQuant;

static FFViveHEVCQuant prepare_quant(const HEVCLocalContext *lc, const HEVCPPS *pps,
                                    int log_size, int c_idx, int skip)
{
    const HEVCSPS *sps = pps->sps;
    const SliceHeader *slice = &lc->parent->sh;
    FFViveHEVCQuant quant;
    quant.matrices = pps->scaling_list_data_present_flag ? &pps->scaling_list : &sps->scaling_list;
    vive_hevc_quant_plan(sps->bit_depth, log_size, sps->chroma_format_idc, c_idx, lc->qp_y,
                         sps->qp_bd_offset, c_idx == 1 ? pps->cb_qp_offset : pps->cr_qp_offset,
                         c_idx == 1 ? slice->slice_cb_qp_offset : slice->slice_cr_qp_offset,
                         c_idx == 1 ? lc->tu.cu_qp_offset_cb : lc->tu.cu_qp_offset_cr,
                         sps->scaling_list_enabled, skip, lc->cu.pred_mode == MODE_INTRA,
                         lc->cu.cu_transquant_bypass_flag, &quant.scale, &quant.shift, &quant.slot);
    return quant;
}

static void scatter_quant(const FFViveHEVCQuant *quant, const int64_t *level,
                          const uint16_t *position, int count, int16_t *coeffs, int log_size)
{
    const ScalingList *sl = quant->matrices;
    vive_hevc_quant_scatter((const uint8_t *)level, count * sizeof(*level),
                            (const uint8_t *)position, count * sizeof(*position),
                            (const uint8_t *)&sl->sl, sizeof(sl->sl),
                            (const uint8_t *)&sl->sl_dc, sizeof(sl->sl_dc),
                            (uint8_t *)coeffs, (1 << (2 * log_size)) * sizeof(*coeffs),
                            log_size, quant->scale, quant->shift, quant->slot, HAVE_BIGENDIAN);
}
