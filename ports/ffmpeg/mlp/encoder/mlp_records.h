/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"

typedef struct {
    uint8_t base[4], shifts[2 * MAX_CHANNELS], matrices[4 * MAX_MATRICES];
    uint8_t matrix_coeff[MAX_MATRICES * MAX_NCHANNELS * sizeof(int32_t)];
    uint8_t channels[80 * MAX_CHANNELS];
} MLPECoding;

static void mlpe_coding(MLPECoding *coding, const DecodingParams *dp,
                        const ChannelParams *channels, const RestartHeader *r)
{
    const MatrixParams *m = &dp->matrix_params;
    coding->base[0] = dp->param_presence_flags;
    coding->base[1] = m->count;
    AV_WL16(coding->base + 2, dp->blocksize);
    for (unsigned i = 0; i < m->count; ++i) {
        uint8_t *row = coding->matrices + 4 * i;
        row[0] = m->outch[i];
        row[1] = m->fbits[i];
        row[2] = m->lsb_bypass[i];
        row[3] = m->noise_shift[i];
    }
    memcpy(coding->matrix_coeff, m->coeff, m->count * sizeof(m->coeff[0]));
    for (unsigned ch = 0; ch <= r->max_matrix_channel; ++ch) {
        coding->shifts[2 * ch] = dp->output_shift[ch];
        coding->shifts[2 * ch + 1] = dp->quant_step_size[ch];
    }
    for (unsigned ch = r->min_channel; ch <= r->max_channel; ++ch) {
        const ChannelParams *cp = channels + ch;
        uint8_t *c = coding->channels + 80 * ch;
        c[0] = cp->codebook;
        c[1] = cp->huff_lsbs;
        AV_WN32(c + 4, (int32_t)cp->huff_offset);
        for (unsigned f = 0; f < NUM_FILTERS; ++f) {
            const FilterParams *fp = &cp->filter_params[f];
            uint8_t *p = c + 8 + f * 36;
            p[0] = fp->order;
            p[1] = fp->shift;
            p[2] = fp->coeff_bits;
            p[3] = fp->coeff_shift;
            memcpy(p + 4, cp->coeff[f], fp->order * sizeof(int32_t));
        }
    }
}

static int compare_decoding_params(MLPEncodeContext *ctx, MLPSubstream *s, unsigned index)
{
    const DecodingParams *prev = index ? &s->b[index - 1].major_decoding_params : restart_decoding_params;
    const ChannelParams *channels = index ? s->b[index - 1].major_channel_params : restart_channel_params;
    const RestartHeader *r = s->cur_restart_header;
    MLPECoding before, now;
    uint64_t changes;
    mlpe_coding(&before, prev, channels, r);
    mlpe_coding(&now, &s->b[index].major_decoding_params, s->b[index].major_channel_params, r);
    av_assert0(vive_mlp_parameter_changes((const uint8_t *)&before, sizeof(before),
        (const uint8_t *)&now, sizeof(now), r->min_channel, r->max_channel, r->max_matrix_channel, &changes));
    return changes;
}
