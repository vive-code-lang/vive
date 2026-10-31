/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static av_cold int wavpack_encode_init(AVCodecContext *avctx)
{
    WavPackEncodeContext *s = avctx->priv_data;
    uint64_t frame_size, config, problem;
    uint32_t previous = s->decorr_filter | (s->num_passes << 8) | (s->num_branches << 16) |
                        ((uint32_t)s->extra_flags << 24);
    s->avctx = avctx;
    if (!vive_wv_encoder_profile((uint32_t)avctx->ch_layout.nb_channels, (uint32_t)avctx->sample_rate,
                                 (uint32_t)avctx->frame_size, (uint32_t)avctx->compression_level,
                                 previous, &frame_size, &config, &problem))
        return AVERROR_EXTERNAL;
    if (problem) {
        if (problem == 1) av_log(avctx, AV_LOG_ERROR, "Invalid channel count: %d\n", avctx->ch_layout.nb_channels);
        else if (problem == 2) av_log(avctx, AV_LOG_ERROR, "invalid block size: %d\n", avctx->frame_size);
        else av_log(avctx, AV_LOG_ERROR, "invalid sample rate: %d\n", avctx->sample_rate);
        return AVERROR(EINVAL);
    }
    avctx->frame_size = frame_size;
    s->decorr_filter = config & 255;
    s->num_passes = (config >> 8) & 255;
    s->num_branches = (config >> 16) & 255;
    s->extra_flags = (config >> 24) & 255;
    s->num_decorrs = decorr_filter_sizes[s->decorr_filter];
    s->decorr_specs = decorr_filters[s->decorr_filter];
    s->delta_decay = 2.0;
    return 0;
}
