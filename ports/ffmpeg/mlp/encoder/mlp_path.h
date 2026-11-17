/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"
#include "libavutil/intreadwrite.h"

static void set_best_codebook(MLPEncodeContext *ctx, MLPSubstream *s)
{
    const RestartHeader *rh = s->cur_restart_header;
    const unsigned count = ctx->number_of_subblocks;
    uint8_t costs[(MAX_HEADER_INTERVAL + 2) * NUM_CODEBOOKS * 8];
    uint8_t parents[(MAX_HEADER_INTERVAL + 2) * NUM_CODEBOOKS];
    uint8_t state[NUM_CODEBOOKS * 4], path[MAX_HEADER_INTERVAL + 2];
    for (unsigned ch = rh->min_channel; ch <= rh->max_channel; ++ch) {
        for (unsigned i = 0; i < count; ++i)
            for (unsigned k = 0; k < NUM_CODEBOOKS; ++k) {
                const BestOffset *bo = &s->b[i].best_offset[ch][k];
                uint8_t *p = costs + (i * NUM_CODEBOOKS + k) * 8;
                AV_WL32(p, bo->bitcount);
                AV_WL32(p + 4, bo->lsb_bits);
            }
        av_assert0(vive_mlp_codebook_path(costs, count * NUM_CODEBOOKS * 8,
                   state, sizeof(state), parents, sizeof(parents), path, sizeof(path), count));
        for (unsigned i = 0; i < count; ++i) {
            MLPBlock *block = &s->b[i];
            ChannelParams *cp = &block->channel_params[ch];
            const BestOffset *bo = &block->best_offset[ch][path[i]];
            cp->codebook = path[i];
            cp->huff_offset = bo->offset;
            cp->huff_lsbs = bo->lsb_bits + block->decoding_params.quant_step_size[ch];
        }
    }
}
