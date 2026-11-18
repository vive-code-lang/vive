/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wmall.h"
static av_cold int decode_init(AVCodecContext *avctx)
{
    WmallDecodeCtx *s = avctx->priv_data;
    uint8_t fields[56] = { 0 };
    uint64_t error;
    av_assert0(vive_wmall_stream_info(avctx->extradata, avctx->extradata_size,
        fields, sizeof(fields), (uint64_t)(int64_t)avctx->block_align, avctx->sample_rate,
        avctx->ch_layout.nb_channels, &error));
    if (error == 1) {
        av_log(avctx, AV_LOG_ERROR, "block_align is not set or invalid\n");
        return AVERROR(EINVAL);
    }
    if (avctx->extradata_size < 18) {
        avpriv_request_sample(avctx, "Unsupported extradata size");
        return AVERROR_PATCHWELCOME;
    }
    s->bits_per_sample = AV_RL32(fields);
    if (error == 3) {
        av_log(avctx, AV_LOG_ERROR, "Unknown bit-depth: %u\n", s->bits_per_sample);
        return AVERROR_INVALIDDATA;
    }
    avctx->sample_fmt = s->bits_per_sample == 16 ? AV_SAMPLE_FMT_S16P : AV_SAMPLE_FMT_S32P;
    if (s->bits_per_sample == 24) avctx->bits_per_raw_sample = 24;
    uint32_t mask = AV_RL32(fields + 4);
    if (mask) {
        av_channel_layout_uninit(&avctx->ch_layout);
        av_channel_layout_from_mask(&avctx->ch_layout, mask);
    }
    if (error == 2) {
        avpriv_request_sample(avctx, "More than " AV_STRINGIFY(WMALL_MAX_CHANNELS) " channels");
        return AVERROR_PATCHWELCOME;
    }
    s->avctx = avctx;
    s->num_channels = AV_RL32(fields + 8);
    s->lfe_channel = AV_RL32(fields + 12);
    s->decode_flags = AV_RL32(fields + 16);
    s->samples_per_frame = AV_RL32(fields + 20);
    s->max_num_subframes = AV_RL32(fields + 24);
    s->subframe_len_bits = AV_RL32(fields + 28);
    s->log2_frame_size = AV_RL32(fields + 32);
    s->min_samples_per_subframe = AV_RL32(fields + 36);
    s->max_frame_size = AV_RL32(fields + 40);
    s->frame_data = av_mallocz(s->max_frame_size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!s->frame_data) return AVERROR(ENOMEM);
    AV_WL32(s->vive_packet + 20, 1);
    s->skip_frame = s->packet_loss = 1;
    s->len_prefix = AV_RL32(fields + 44);
    s->dynamic_range_compression = AV_RL32(fields + 48);
    s->bV3RTM = AV_RL32(fields + 52);
    for (int ch = 0; ch < s->num_channels; ++ch)
        s->channel[ch].prev_block_len = s->samples_per_frame;
    if (error == 4) {
        av_log(avctx, AV_LOG_ERROR, "invalid number of subframes %u\n", s->max_num_subframes);
        return AVERROR_INVALIDDATA;
    }
    s->frame = av_frame_alloc();
    return s->frame ? 0 : AVERROR(ENOMEM);
}
