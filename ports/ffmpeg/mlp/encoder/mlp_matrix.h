/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"

static void lossless_matrix_coeffs(MLPEncodeContext *ctx, MLPSubstream *s)
{
    MatrixParams *mp = &s->b[1].decoding_params.matrix_params;
    RestartHeader *rh = s->cur_restart_header;
    mp->count = 0;
    if (ctx->num_channels - 2 != 2)
        return;
    uint8_t stats[80];
    unsigned left = rh->min_channel, right = rh->max_channel;
    av_assert0(vive_mlp_matrix_stats_init(stats, sizeof(stats)));
    for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
        const DecodingParams *dp = &s->b[j].decoding_params;
        size_t n = dp->blocksize * 4;
        av_assert0(vive_mlp_matrix_stats((const uint8_t *)dp->sample_buffer[left], n,
                   (const uint8_t *)dp->sample_buffer[right], n, stats, sizeof(stats), HAVE_BIGENDIAN));
    }
    uint64_t count, side, decode, encode, bits;
    av_assert0(vive_mlp_choose_matrix(stats, sizeof(stats), ctx->rematrix_precision,
                                      &count, &side, &decode, &encode, &bits));
    if (count) {
        unsigned target = left + side, other = side ? left : right;
        mp->count = count;
        mp->outch[0] = target;
        mp->fbits[0] = bits;
        mp->coeff[0][target] = mp->forco[0][target] = 1 << 14;
        mp->coeff[0][other] = decode;
        mp->forco[0][other] = encode;
    }
}

static void rematrix_channels(MLPEncodeContext *ctx, MLPSubstream *s)
{
    MatrixParams *mp = &s->b[1].decoding_params.matrix_params;
    if (!mp->count)
        return;
    const unsigned target = mp->outch[0];
    const unsigned other = target == s->cur_restart_header->min_channel
                         ? s->cur_restart_header->max_channel : s->cur_restart_header->min_channel;
    uint64_t any = 0;
    for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
        DecodingParams *dp = &s->b[j].decoding_params;
        size_t n = dp->blocksize * 4;
        uint64_t used;
        av_assert0(vive_mlp_matrix_plane((uint8_t *)dp->sample_buffer[target], n,
                   (const uint8_t *)dp->sample_buffer[other], n,
                   (uint8_t *)dp->matrix_params.bypassed_lsbs[0], dp->blocksize,
                   (uint32_t)mp->forco[0][other], (uint32_t)mp->coeff[0][other], HAVE_BIGENDIAN, &used));
        any |= used;
    }
    mp->lsb_bypass[0] = any;
}
