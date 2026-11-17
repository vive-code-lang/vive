/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"

static void write_major_sync(MLPEncodeContext *ctx, uint8_t *dst, int size)
{
    uint8_t fields[80];
    const uint32_t values[] = {
        ctx->coded_sample_fmt[0], ctx->coded_sample_fmt[1],
        ctx->coded_sample_rate[0], ctx->coded_sample_rate[1], ctx->channel_arrangement,
        ctx->multichannel_type6ch, ctx->multichannel_type8ch, ctx->ch2_presentation_mod,
        ctx->ch6_presentation_mod, ctx->ch8_presentation_mod, ctx->channel_arrangement8,
        ctx->flags, ctx->coded_peak_bitrate, ctx->num_substreams, ctx->substream_info,
        ctx->fs, ctx->wordlength, ctx->channel_occupancy, ctx->summary_info, ctx->thd_substream_info
    };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); ++i)
        AV_WL32(fields + i * 4, values[i]);
    av_assert0(vive_mlp_write_major(dst, size, fields, sizeof(fields),
                                    ctx->avctx->codec_id == AV_CODEC_ID_TRUEHD));
}

static uint64_t write_block_data_bits(MLPEncodeContext *ctx, MLPSubstream *s,
                                     uint8_t *buf, size_t size, uint64_t start, unsigned index)
{
    const DecodingParams *dp = &s->b[index].major_decoding_params;
    const RestartHeader *rh = s->cur_restart_header;
    const MatrixParams *mp = &dp->matrix_params;
    uint8_t desc[MAX_CHANNELS * 8];
    unsigned mask = 0;
    for (unsigned mat = 0; mat < mp->count; ++mat)
        mask |= !!mp->lsb_bypass[mat] << mat;
    for (unsigned ch = rh->min_channel; ch <= rh->max_channel; ++ch) {
        const ChannelParams *cp = &s->b[index].major_channel_params[ch];
        uint8_t *p = desc + ch * 8;
        p[0] = cp->codebook;
        p[1] = cp->huff_lsbs;
        p[2] = dp->quant_step_size[ch];
        AV_WL32(p + 4, cp->huff_offset);
    }
    uint64_t end;
    av_assert0(vive_mlp_write_residuals((const uint8_t *)dp->sample_buffer,
        sizeof(dp->sample_buffer), (const uint8_t *)mp->bypassed_lsbs,
        sizeof(mp->bypassed_lsbs), desc, sizeof(desc), buf, size,
        start, dp->blocksize, rh->min_channel, rh->max_channel + 1,
        mp->count, mask, MAX_BLOCKSIZE, HAVE_BIGENDIAN, &end));
    return end;
}
