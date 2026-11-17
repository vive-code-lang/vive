/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"
#include "libavutil/intreadwrite.h"

static void input_data_internal(MLPEncodeContext *ctx, MLPSubstream *s,
                                uint8_t **const samples, int count, int wide)
{
    MLPBlock *block = &s->b[ctx->frame_index];
    unsigned bits = 0, checksum = 0;
    for (unsigned ch = 0; ch <= s->restart_header.max_channel; ++ch) {
        uint64_t width, partial;
        av_assert0(vive_mlp_encode_plane(samples[ch], (size_t)count * (wide ? 4 : 2),
                   (uint8_t *)block->inout_buffer[ch], ctx->avctx->frame_size * 4,
                   count, ctx->avctx->frame_size, wide, ch, HAVE_BIGENDIAN, &width, &partial));
        bits = FFMAX(bits, width);
        checksum ^= partial;
    }
    block->max_output_bits = bits;
    block->lossless_check_data = checksum;
}

static void sample_shifts(MLPEncodeContext *ctx, MLPSubstream *s, int output)
{
    const RestartHeader *rh = s->cur_restart_header;
    unsigned last = output ? rh->max_matrix_channel : rh->max_channel;
    DecodingParams *first = &s->b[1].decoding_params;
    for (unsigned ch = 0; ch <= last; ++ch) {
        uint64_t mask = 0, shift;
        for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
            const DecodingParams *dp = &s->b[j].decoding_params;
            uint64_t partial;
            av_assert0(vive_mlp_plane_mask((const uint8_t *)dp->sample_buffer[ch],
                       dp->blocksize * 4, HAVE_BIGENDIAN, &partial));
            mask |= partial;
        }
        av_assert0(vive_mlp_zero_shift(mask, output ? 7 : 15, 0, &shift));
        if (output) {
            first->output_shift[ch] = shift;
            for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
                DecodingParams *dp = &s->b[j].decoding_params;
                av_assert0(vive_mlp_shift_plane((uint8_t *)dp->sample_buffer[ch],
                           dp->blocksize * 4, shift, HAVE_BIGENDIAN));
            }
        } else
            first->quant_step_size[ch] = shift;
    }
}

static void determine_output_shift(MLPEncodeContext *ctx, MLPSubstream *s)
{
    sample_shifts(ctx, s, 1);
}

static void determine_quant_step_size(MLPEncodeContext *ctx, MLPSubstream *s)
{
    sample_shifts(ctx, s, 0);
}

static void code_filter_coeffs(MLPEncodeContext *ctx, FilterParams *fp, const int32_t *coeffs)
{
    uint64_t bits, shift;
    av_assert0(vive_mlp_coeff_width((const uint8_t *)coeffs, fp->order * 4,
                                   HAVE_BIGENDIAN, &bits, &shift));
    fp->coeff_bits = bits;
    fp->coeff_shift = shift;
}

static void generate_2_noise_channels(MLPEncodeContext *ctx, MLPSubstream *s)
{
    RestartHeader *rh = s->cur_restart_header;
    uint64_t seed = rh->noisegen_seed;
    for (unsigned j = 0; j <= ctx->cur_restart_interval; ++j) {
        DecodingParams *dp = &s->b[j].decoding_params;
        size_t bytes = dp->blocksize * 4;
        av_assert0(vive_mlp_encode_noise((uint8_t *)dp->sample_buffer[ctx->num_channels - 1], bytes,
                   (uint8_t *)dp->sample_buffer[ctx->num_channels - 2], bytes,
                   dp->blocksize, rh->noise_shift, seed, HAVE_BIGENDIAN, &seed));
    }
    rh->noisegen_seed = seed & 0xffffff;
}

static void determine_bits(MLPEncodeContext *ctx, MLPSubstream *s)
{
    const RestartHeader *rh = s->cur_restart_header;
    for (unsigned index = 0; index < ctx->number_of_subblocks; ++index) {
        MLPBlock *block = &s->b[index];
        DecodingParams *dp = &block->decoding_params;
        for (unsigned ch = rh->min_channel; ch <= rh->max_channel; ++ch) {
            uint8_t choices[NUM_CODEBOOKS * 20];
            av_assert0(vive_mlp_choose_offsets((const uint8_t *)dp->sample_buffer[ch],
                dp->blocksize * 4, choices, sizeof(choices), dp->quant_step_size[ch],
                !!block->channel_params[ch].filter_params[FIR].order,
                ctx->max_codebook_search, HAVE_BIGENDIAN));
            for (unsigned book = 0; book < NUM_CODEBOOKS; ++book) {
                const uint8_t *p = choices + book * 20;
                BestOffset *bo = &block->best_offset[ch][book];
                bo->offset = AV_RL32(p);
                bo->bitcount = AV_RL32(p + 4);
                bo->lsb_bits = AV_RL32(p + 8);
                bo->min = AV_RL32(p + 12);
                bo->max = AV_RL32(p + 16);
            }
        }
    }
}
