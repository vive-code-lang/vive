/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC parameter sets. Copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet, Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_parameters.h>

typedef struct ViveRPSInput {
    GetBitContext *gb;
    const HEVCSPS *sps;
    const ShortTermRPS *current, *reference;
} ViveRPSInput;

bool ff_vive_rps_bit(uint64_t job, uint64_t *value)
{
    *value = get_bits1(((ViveRPSInput *)(uintptr_t)job)->gb);
    return true;
}

bool ff_vive_rps_ue(uint64_t job, uint64_t *value)
{
    *value = get_ue_golomb_long(((ViveRPSInput *)(uintptr_t)job)->gb);
    return true;
}

bool ff_vive_rps_previous(uint64_t job, uint64_t *count)
{
    ViveRPSInput *in = (ViveRPSInput *)(uintptr_t)job;
    in->reference = in->current - 1;
    *count = in->reference->num_delta_pocs;
    return true;
}

bool ff_vive_rps_indexed(uint64_t job, uint64_t slot, uint64_t *count)
{
    ViveRPSInput *in = (ViveRPSInput *)(uintptr_t)job;
    in->reference = &in->sps->st_rps[slot];
    *count = in->reference->num_delta_pocs;
    return true;
}

bool ff_vive_rps_delta(uint64_t job, uint64_t slot, uint64_t *value)
{
    const ViveRPSInput *in = (ViveRPSInput *)(uintptr_t)job;
    *value = (int64_t)in->reference->delta_poc[slot];
    return true;
}

int ff_hevc_decode_short_term_rps(GetBitContext *gb, AVCodecContext *avctx,
                                  ShortTermRPS *rps, const HEVCSPS *sps, int is_slice_header)
{
    ViveRPSInput input = { .gb = gb, .sps = sps, .current = rps };
    uint8_t fields[] = { rps->delta_idx, rps->num_negative_pics, rps->num_delta_pocs,
                         rps->rps_idx_num_delta_pocs, rps->abs_delta_rps, rps->abs_delta_rps >> 8,
                         rps->delta_rps_sign, rps->rps_predict, rps->use_delta };
    uint64_t mask, error, detail;
    if (!vive_hevc_short_term_rps((uintptr_t)&input, sps->nb_st_rps, rps == sps->st_rps,
                                 is_slice_header, HAVE_BIGENDIAN, fields, sizeof(fields),
                                 (uint8_t *)rps->delta_poc, sizeof(rps->delta_poc),
                                 &mask, &error, &detail))
        return AVERROR_INVALIDDATA;
    rps->used = mask;
    rps->delta_idx = fields[0];
    rps->num_negative_pics = fields[1];
    rps->num_delta_pocs = fields[2];
    rps->rps_idx_num_delta_pocs = fields[3];
    rps->abs_delta_rps = fields[4] | fields[5] << 8;
    rps->delta_rps_sign = fields[6];
    rps->rps_predict = fields[7];
    rps->use_delta = fields[8];
    switch (error) {
    case 0: return 0;
    case 1: av_log(avctx, AV_LOG_ERROR, "Invalid value of delta_idx in slice header RPS: %d > %d.\n", (int)detail, sps->nb_st_rps); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Invalid value of abs_delta_rps: %d\n", (int)detail); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Invalid num_delta_pocs: %d\n", (int)detail); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Too many refs in a short term RPS.\n"); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "Invalid value of delta_poc: %d\n", (int)detail); break;
    }
    return AVERROR_INVALIDDATA;
}
