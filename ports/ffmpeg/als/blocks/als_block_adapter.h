/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Project FFmpeg's ALS channel planes, coefficient storage and bit cursor.
 */
#ifndef VIVE_FFMPEG_ALS_BLOCK_ADAPTER_H
#define VIVE_FFMPEG_ALS_BLOCK_ADAPTER_H
#include "als_block_exports.h"

static size_t als_packet_extent(const GetBitContext *gb)
{
    return gb->buffer ? ((gb->size_in_bits + 7U) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE : 0;
}

static void als_commit_cursor(GetBitContext *gb, uint64_t next)
{
    skip_bits_long(gb, (int)next - get_bits_count(gb));
}

static int32_t decode_rice(GetBitContext *gb, unsigned int k)
{
    uint64_t next, value;
    if (!vive_als_rice_word(gb->buffer, als_packet_extent(gb), get_bits_count(gb),
                            gb->size_in_bits, k, &next, &value))
        return 0;
    als_commit_cursor(gb, next);
    return (int32_t)value;
}

static void get_block_sizes(ALSDecContext *ctx, unsigned int *div_blocks, uint32_t *bs_info)
{
    GetBitContext *gb = &ctx->gb;
    uint64_t next, info, count;
    if (!vive_als_block_sizes(gb->buffer, als_packet_extent(gb), get_bits_count(gb), gb->size_in_bits,
                              ctx->sconf.block_switching, ctx->sconf.frame_length, ctx->cur_frame_length,
                              *bs_info, (uint8_t *)div_blocks, sizeof(*div_blocks) * 32,
                              HAVE_BIGENDIAN, &next, &info, &count)) {
        ctx->num_blocks = 0;
        return;
    }
    als_commit_cursor(gb, next);
    ctx->num_blocks = count;
    *bs_info = info;
}

bool ff_vive_als_block_diagnostic(uint64_t handle, uint64_t event, uint64_t arg)
{
    AVCodecContext *avctx = ((ALSDecContext *)(uintptr_t)handle)->avctx;
    static const struct { int level; const char *message; } messages[] = {
        [1] = { AV_LOG_WARNING, "Block length is not evenly divisible by the number of subblocks.\n" },
        [2] = { AV_LOG_ERROR, "k invalid for rice code.\n" },
        [3] = { AV_LOG_ERROR, "Predictor order too large.\n" },
        [4] = { AV_LOG_ERROR, "quant_cof %"PRId32" is out of range.\n" },
        [5] = { AV_LOG_ERROR, "r overflow\n" },
        [6] = { AV_LOG_ERROR, "Sub block length smaller or equal start\n" },
        [7] = { AV_LOG_WARNING, "Invalid channel pair.\n" },
    };
    av_log(avctx, messages[event].level, messages[event].message, (int32_t)arg);
    return true;
}

static void als_block_config(const ALSDecContext *ctx, uint8_t cfg[52])
{
    const ALSSpecificConfig *s = &ctx->sconf;
    const uint32_t fields[] = { s->resolution, s->floating, ctx->avctx->bits_per_raw_sample,
                                s->adapt_order, s->coef_table, s->long_term_prediction,
                                s->max_order, s->bgmc, s->sb_part, s->rlslms, ctx->s_max,
                                ctx->ltp_lag_length, !s->mc_coding || ctx->js_switch };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(fields); i++)
        AV_WL32(cfg + 4 * i, fields[i]);
}

/* Correlation runs between reading residuals and restoring a multichannel
 * block. Copy scalar object representations, including any untouched fields.
 */
static void als_block_fields(ALSBlockData *block, uint8_t state[48], int store)
{
    void *fields[] = { block->const_block, &block->js_blocks, block->shift_lsbs, block->opt_order,
                       block->store_prev_samples, block->use_ltp, block->ltp_lag,
                       &block->ltp_gain[0], &block->ltp_gain[1], &block->ltp_gain[2],
                       &block->ltp_gain[3], &block->ltp_gain[4] };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(fields); i++) {
        if (store)
            AV_WN32(fields[i], AV_RL32(state + 4 * i));
        else
            AV_WL32(state + 4 * i, AV_RN32(fields[i]));
    }
}

static int als_pair_role(const ALSBlockData *block)
{
    return !block->raw_other ? 0 : (block->raw_other > block->raw_samples ? 1 : 2);
}

static int read_block(ALSDecContext *ctx, ALSBlockData *block)
{
    GetBitContext *gb = &ctx->gb;
    uint8_t cfg[52], state[48], temp[128];
    uint64_t next, reason;
    als_block_config(ctx, cfg);
    als_block_fields(block, state, 0);
    if (!vive_als_block_read((uintptr_t)ctx, gb->buffer, als_packet_extent(gb), get_bits_count(gb),
                             gb->size_in_bits, cfg, sizeof(cfg), state, sizeof(state),
                             (uint8_t *)block->quant_cof, 4 * ctx->sconf.max_order,
                             (uint8_t *)block->raw_samples, 4 * block->block_length,
                             temp, sizeof(temp), ctx->bgmc_lut, ctx->sconf.bgmc ? 4096 : 0,
                             (uint8_t *)ctx->bgmc_lut_status, ctx->sconf.bgmc ? 16 : 0,
                             block->block_length, block->ra_block, als_pair_role(block), HAVE_BIGENDIAN,
                             &next, &reason))
        return AVERROR_INVALIDDATA;
    als_block_fields(block, state, 1);
    als_commit_cursor(gb, next);
    return reason == 2 ? AVERROR_PATCHWELCOME : (reason ? AVERROR_INVALIDDATA : 0);
}

static int decode_block(ALSDecContext *ctx, ALSBlockData *block)
{
    const int order = ctx->sconf.max_order;
    const size_t plane_size = 4 * (order + block->block_length);
    uint8_t cfg[52], state[48];
    als_block_config(ctx, cfg);
    als_block_fields(block, state, 0);
    return vive_als_restore(cfg, sizeof(cfg), state, sizeof(state), (uint8_t *)(block->raw_samples - order),
                            plane_size, block->raw_other ? (const uint8_t *)(block->raw_other - order) : NULL,
                            block->raw_other ? plane_size : 0, (const uint8_t *)block->quant_cof, 4 * order,
                            (uint8_t *)block->lpc_cof, 4 * order, (uint8_t *)block->prev_raw_samples, 4 * order,
                            block->block_length, block->ra_block, als_pair_role(block), HAVE_BIGENDIAN)
               ? 0 : AVERROR_INVALIDDATA;
}

static int als_channel_group(ALSDecContext *ctx, unsigned int ra, unsigned int ch,
                             const unsigned int *div, int pair)
{
    const int order = ctx->sconf.max_order, frame = ctx->sconf.frame_length;
    const size_t extent = 4 * (order + frame), coefs = 4 * order;
    GetBitContext *gb = &ctx->gb;
    ALSBlockData bd = {
        .const_block = ctx->const_block, .shift_lsbs = ctx->shift_lsbs, .opt_order = ctx->opt_order,
        .store_prev_samples = ctx->store_prev_samples, .use_ltp = ctx->use_ltp,
        .ltp_lag = ctx->ltp_lag, .ltp_gain = ctx->ltp_gain[0],
    };
    uint8_t cfg[52], state[48], temp[128];
    uint64_t next, reason;
    als_block_config(ctx, cfg);
    als_block_fields(&bd, state, 0);
    if (!vive_als_channel_group((uintptr_t)ctx, gb->buffer, als_packet_extent(gb), get_bits_count(gb),
                                gb->size_in_bits, cfg, sizeof(cfg), state, sizeof(state),
                                (const uint8_t *)div, 4 * ctx->num_blocks,
                                (uint8_t *)(ctx->raw_samples[ch] - order), extent,
                                pair ? (uint8_t *)(ctx->raw_samples[ch + 1] - order) : NULL, pair ? extent : 0,
                                (uint8_t *)ctx->quant_cof[0], coefs, (uint8_t *)ctx->lpc_cof[0], coefs,
                                (uint8_t *)ctx->prev_raw_samples, coefs, temp, sizeof(temp),
                                ctx->bgmc_lut, ctx->sconf.bgmc ? 4096 : 0,
                                (uint8_t *)ctx->bgmc_lut_status, ctx->sconf.bgmc ? 16 : 0,
                                ctx->num_blocks, frame, ra, pair, HAVE_BIGENDIAN, &next, &reason))
        return AVERROR_INVALIDDATA;
    als_block_fields(&bd, state, 1);
    als_commit_cursor(gb, next);
    return reason == 2 ? AVERROR_PATCHWELCOME : (reason ? AVERROR_INVALIDDATA : 0);
}

static int decode_blocks_ind(ALSDecContext *ctx, unsigned ra, unsigned ch, const unsigned *div, unsigned *js)
{
    return als_channel_group(ctx, ra, ch, div, 0);
}

static int decode_blocks(ALSDecContext *ctx, unsigned ra, unsigned ch, const unsigned *div, unsigned *js)
{
    return als_channel_group(ctx, ra, ch, div, 1);
}
#endif
