/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avc_ps.h>
#include <bit_context.h>

static void remove_sps(H264ParamSets *sets, int id)
{
    av_refstruct_unref(&sets->sps_list[id]);
}

static void remove_pps(H264ParamSets *sets, int id)
{
    av_refstruct_unref(&sets->pps_list[id]);
}

bool ff_vive_avps_drop_sps(uint64_t sets, uint64_t id)
{
    remove_sps((H264ParamSets *)(uintptr_t)sets, id);
    return true;
}

bool ff_vive_avps_drop_pps(uint64_t sets, uint64_t id)
{
    remove_pps((H264ParamSets *)(uintptr_t)sets, id);
    return true;
}

bool ff_vive_avps_drop_active(uint64_t sets)
{
    H264ParamSets *ps = (H264ParamSets *)(uintptr_t)sets;
    av_refstruct_unref(&ps->pps);
    ps->sps = NULL;
    return true;
}

void ff_h264_ps_uninit(H264ParamSets *ps)
{
    vive_avc_ps_clear((uintptr_t)ps, FF_ARRAY_ELEMS(ps->sps_list), FF_ARRAY_ELEMS(ps->pps_list));
}

bool ff_vive_avps_scaling_diagnostic(uint64_t value)
{
    av_log(NULL, AV_LOG_ERROR, "delta scale %d is invalid\n", (int)value);
    return true;
}

static int decode_scaling_matrices(GetBitContext *gb, const SPS *sps, const PPS *pps, int is_sps,
                                   int present, uint16_t *mask, uint8_t small[6][16], uint8_t large[6][64])
{
    FFViveH26xBits r = ff_vive_h26x_bits(gb);
    uint64_t next, out_mask, status;
    /* SPS writes its own two banks. PPS can also borrow the distinct baseline SPS banks. */
    if (!vive_avc_ps_matrices(&small[0][0], sizeof(sps->scaling_matrix4),
                              &large[0][0], sizeof(sps->scaling_matrix8),
                              is_sps ? NULL : &sps->scaling_matrix4[0][0], is_sps ? 0 : sizeof(sps->scaling_matrix4),
                              is_sps ? NULL : &sps->scaling_matrix8[0][0], is_sps ? 0 : sizeof(sps->scaling_matrix8),
                              r.data, r.bytes, r.pos, r.limit, is_sps, sps->scaling_matrix_present,
                              pps ? pps->transform_8x8_mode : 0, sps->chroma_format_idc, present,
                              AVERROR_INVALIDDATA, &next, &out_mask, &status))
        return AVERROR_BUG;
    ff_vive_h26x_at(gb, next);
    *mask = out_mask;
    return (int)status;
}

static bool avc_bind_dequant(PPS *pps)
{
    uint8_t banks[12];
    const SPS *sps = pps->sps;
    if (!vive_avc_ps_dequant(&pps->scaling_matrix4[0][0], sizeof(pps->scaling_matrix4),
                             &pps->scaling_matrix8[0][0], sizeof(pps->scaling_matrix8),
                             (uint8_t *)pps->dequant4_buffer, sizeof(pps->dequant4_buffer),
                             (uint8_t *)pps->dequant8_buffer, sizeof(pps->dequant8_buffer), banks, sizeof(banks),
                             sps->bit_depth_luma, pps->transform_8x8_mode, sps->transform_bypass, HAVE_BIGENDIAN))
        return false;
    for (unsigned i = 0; i < 6; i++) {
        pps->dequant4_coeff[i] = pps->dequant4_buffer[banks[i]];
        pps->dequant8_coeff[i] = banks[6+i] == UINT8_MAX ? NULL : pps->dequant8_buffer[banks[6+i]];
    }
    return true;
}

#include <avc_ps_sps_adapter.h>
#include <avc_ps_pps_adapter.h>
