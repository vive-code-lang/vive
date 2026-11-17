/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_FILTER_CONTROL_LOCAL
#include VIVE_AVC_FILTER_CONTROL_LOCAL
#else
#include <vive_avc_filter_control.h>
#endif
#include "bit_context.h"

static int ff_vive_filter_params(const H264Context *h, H264SliceContext *sl, const PPS *pps)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(&sl->gb);
    uint64_t finish, mode, alpha, beta, error, first, second;
    if (!vive_avc_filter_params(bits.data, bits.bytes, bits.pos, bits.limit,
                                pps->deblocking_filter_parameters_present, &finish, &mode,
                                &alpha, &beta, &error, &first, &second))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(&sl->gb, finish);
    sl->deblocking_filter = mode;
    sl->slice_alpha_c0_offset = alpha;
    sl->slice_beta_offset = beta;
    if (error == 1)
        av_log(h->avctx, AV_LOG_ERROR, "deblocking_filter_idc %u out of range\n", (unsigned)first);
    if (error == 2)
        av_log(h->avctx, AV_LOG_ERROR, "deblocking filter parameters %d %d out of range\n",
               (int)first, (int)second);
    return error ? AVERROR_INVALIDDATA : 0;
}

static void ff_vive_filter_policy(H264Context *h, H264SliceContext *sl, const H2645NAL *nal)
{
    uint64_t mode, delayed, threshold;
    const PPS *pps = h->ps.pps;
    vive_avc_filter_policy(h->avctx->skip_loop_filter, h->nal_unit_type, sl->slice_type_nos,
                           nal->ref_idc, sl->deblocking_filter, h->nb_slice_ctx,
                           !!(h->avctx->flags2 & AV_CODEC_FLAG2_FAST), h->postpone_filter,
                           sl->slice_alpha_c0_offset, sl->slice_beta_offset,
                           pps->chroma_qp_index_offset[0], pps->chroma_qp_index_offset[1],
                           h->ps.sps->bit_depth_luma, &mode, &delayed, &threshold);
    sl->deblocking_filter = mode;
    h->postpone_filter = delayed;
    sl->qp_thresh = threshold;
}
