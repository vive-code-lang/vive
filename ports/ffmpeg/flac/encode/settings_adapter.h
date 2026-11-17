/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg FLAC encoder, Copyright (c) 2006 Justin Ruggles. */
#include "flac_enc_settings.h"
#include "libavutil/intreadwrite.h"

static int flac_configure_encoder(FlacEncodeContext *s, uint64_t *layout_notice)
{
    AVCodecContext *ctx = s->avctx;
    CompressionOptions *o = &s->options;
    int channels = ctx->ch_layout.nb_channels;
    uint8_t ids[FLAC_MAX_CHANNELS * 4];
    uint64_t bits, code, extra, notice, frame;
    uint64_t level, ms, lpc, first, last, search, pmin, pmax;

    if (!vive_flac_enc_depth(av_get_bytes_per_sample(ctx->sample_fmt), ctx->bits_per_raw_sample,
                             ctx->strict_std_compliance <= FF_COMPLIANCE_EXPERIMENTAL,
                             &bits, &code, &notice))
        return AVERROR(EINVAL);
    ctx->bits_per_raw_sample = bits;
    s->bps_code = code;
    if (notice == 1)
        av_log(ctx, AV_LOG_WARNING, "encoding as 24 bits-per-sample\n");
    else if (notice == 2)
        av_log(ctx, AV_LOG_WARNING, "encoding as 24 bits-per-sample, more is considered "
               "experimental. Add -strict experimental if you want "
               "to encode more than 24 bits-per-sample\n");

    for (int i = 0; i < FFMIN(channels, FLAC_MAX_CHANNELS); ++i)
        AV_WL32(ids + i * 4, av_channel_layout_channel_from_index(&ctx->ch_layout, i));
    if (!vive_flac_enc_layout(ids, sizeof(ids), channels,
                              ctx->ch_layout.order == AV_CHANNEL_ORDER_UNSPEC, layout_notice)) {
        av_log(ctx, AV_LOG_ERROR, "%d channels not supported (max %d)\n", channels, FLAC_MAX_CHANNELS);
        return AVERROR(EINVAL);
    }
    s->channels = channels;
    if (!vive_flac_enc_rate(ctx->sample_rate, &code, &extra)) {
        if (ctx->sample_rate >= 1)
            av_log(ctx, AV_LOG_ERROR, "%d Hz not supported\n", ctx->sample_rate);
        return AVERROR(EINVAL);
    }
    s->samplerate = ctx->sample_rate;
    s->sr_code[0] = code;
    s->sr_code[1] = extra;

    if (!vive_flac_enc_profile(ctx->compression_level, o->lpc_type, o->min_prediction_order,
                               o->max_prediction_order, o->prediction_order_method,
                               o->min_partition_order, o->max_partition_order,
                               &level, &ms, &lpc, &first, &last, &search, &pmin, &pmax, &notice))
        return AVERROR_EXTERNAL;
    o->compression_level = level;
    o->block_time_ms = ms;
    o->lpc_type = lpc;
    o->min_prediction_order = first;
    o->max_prediction_order = last;
    o->prediction_order_method = search;
    o->min_partition_order = pmin;
    o->max_partition_order = pmax;
    if ((notice >> 8) & 255)
        av_log(ctx, AV_LOG_WARNING, "invalid min prediction order %d, clamped to %d\n",
               (int)(notice >> 8) & 255, MAX_FIXED_ORDER);
    if ((notice >> 16) & 255)
        av_log(ctx, AV_LOG_WARNING, "invalid max prediction order %d, clamped to %d\n",
               (int)(notice >> 16) & 255, MAX_FIXED_ORDER);
    switch (notice & 255) {
    case 1:
        av_log(ctx, AV_LOG_ERROR, "invalid compression level: %d\n", o->compression_level);
        return AVERROR(EINVAL);
    case 2:
        av_log(ctx, AV_LOG_ERROR, "invalid partition orders: min=%d max=%d\n",
               o->min_partition_order, o->max_partition_order);
        return AVERROR(EINVAL);
    case 3:
        av_log(ctx, AV_LOG_ERROR, "invalid prediction orders: min=%d max=%d\n",
               o->min_prediction_order, o->max_prediction_order);
        return AVERROR(EINVAL);
    }
    if (!vive_flac_enc_block(ctx->sample_rate, ms, ctx->frame_size, &frame)) {
        av_log(ctx, AV_LOG_ERROR, "invalid block size: %d\n", ctx->frame_size);
        return AVERROR(EINVAL);
    }
    ctx->frame_size = s->max_blocksize = frame;
    return 0;
}

static void write_streaminfo(FlacEncodeContext *s, uint8_t *header)
{
    av_assert0(vive_flac_enc_streaminfo(header, FLAC_STREAMINFO_SIZE, s->md5sum, sizeof(s->md5sum),
               s->max_blocksize, s->min_framesize, s->max_framesize, s->samplerate, s->channels,
               s->avctx->bits_per_raw_sample, s->sample_count));
}

static int flac_get_max_frame_size(int blocksize, int channels, int bits)
{
    uint64_t size;
    av_assert0(vive_flac_enc_frame_limit(blocksize, channels, bits, &size));
    return size;
}
