/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"

static int apply_filter(MLPEncodeContext *ctx, MLPSubstream *s, int channel)
{
    const ChannelParams *cp = &s->b[1].channel_params[channel];
    const FilterParams *f = &cp->filter_params[FIR], *r = &cp->filter_params[IIR];
    unsigned shift = s->b[1].decoding_params.quant_step_size[channel];
    int32_t *fir = ctx->filter_state[FIR], *iir = ctx->filter_state[IIR];
    const int32_t *start = s->b[0].decoding_params.sample_buffer[channel];
    memcpy(fir, start, 8 * sizeof(*fir));
    memcpy(iir, start, 8 * sizeof(*iir));
    size_t at = 8;
    for (unsigned j = 1; j <= ctx->cur_restart_interval; ++j) {
        const DecodingParams *dp = &s->b[j].decoding_params;
        if (!dp->blocksize)
            break;
        uint64_t accepted;
        av_assert0(vive_mlp_predict_block((const uint8_t *)dp->sample_buffer[channel], dp->blocksize * 4,
            (const uint8_t *)cp->coeff[FIR], f->order * 4, (const uint8_t *)cp->coeff[IIR], r->order * 4,
            (uint8_t *)fir, sizeof(ctx->filter_state[FIR]), (uint8_t *)iir, sizeof(ctx->filter_state[IIR]),
            at, f->shift, shift, cp->codebook, HAVE_BIGENDIAN, &accepted));
        if (!accepted)
            return -1;
        at += dp->blocksize;
    }
    at = 0;
    for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
        DecodingParams *dp = &s->b[j].decoding_params;
        memcpy(dp->sample_buffer[channel], iir + at, dp->blocksize * sizeof(*iir));
        at += dp->blocksize;
    }
    return 0;
}
