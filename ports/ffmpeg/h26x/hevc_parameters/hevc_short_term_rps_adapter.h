/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC parameter sets. Copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet, Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_parameters.h>

#include <bit_context.h>

int ff_hevc_decode_short_term_rps(GetBitContext *gb, AVCodecContext *avctx,
                                  ShortTermRPS *rps, const HEVCSPS *sps, int is_slice_header)
{
    FFViveH26xBits reader = ff_vive_h26x_bits(gb);
    const int first = rps == sps->st_rps;
    /* A sequence-set entry can borrow its predecessor. A slice instead
     * selects among the SPS entries, disjoint from its own output object. */
    const ShortTermRPS *refs = is_slice_header ? sps->st_rps : first ? NULL : rps - 1;
    const size_t ref_bytes = first ? 0 : is_slice_header ? sizeof(sps->st_rps) : sizeof(*refs);
    uint8_t fields[] = { rps->delta_idx, rps->num_negative_pics, rps->num_delta_pocs,
                         rps->rps_idx_num_delta_pocs, rps->abs_delta_rps, rps->abs_delta_rps >> 8,
                         rps->delta_rps_sign, rps->rps_predict, rps->use_delta };
    uint64_t next, mask, error, detail;
    if (!vive_hevc_short_term_rps(reader.data, reader.bytes, reader.pos, reader.limit,
                                 (const uint8_t *)refs, ref_bytes, sizeof(*refs),
                                 offsetof(ShortTermRPS, num_delta_pocs), sps->nb_st_rps, first,
                                 is_slice_header, HAVE_BIGENDIAN, fields, sizeof(fields),
                                 (uint8_t *)rps->delta_poc, sizeof(rps->delta_poc),
                                 &next, &mask, &error, &detail))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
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
