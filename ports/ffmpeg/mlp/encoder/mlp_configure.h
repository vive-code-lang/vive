/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_encoder.h"
#include "lpc_arithmetic.h"

static av_cold int mlp_encode_init(AVCodecContext *avctx)
{
    static AVOnce once = AV_ONCE_INIT;
    MLPEncodeContext *c = avctx->priv_data;
    const unsigned channels = avctx->ch_layout.nb_channels;
    const int truehd = avctx->codec_id == AV_CODEC_ID_TRUEHD;
    uint8_t settings[60];
    c->avctx = avctx;
    if (!vive_mlp_encode_settings(settings, sizeof(settings), avctx->sample_rate,
            avctx->sample_fmt == AV_SAMPLE_FMT_S32P, channels,
            av_channel_layout_subset(&avctx->ch_layout, UINT64_MAX), truehd, c->max_restart_interval))
        return AVERROR_INVALIDDATA;
    avctx->frame_size = AV_RL32(settings);
    c->coded_sample_rate[0] = AV_RL32(settings + 4);
    c->coded_sample_rate[1] = 15;
    c->fs = AV_RL32(settings + 8);
    c->coded_sample_fmt[0] = AV_RL32(settings + 12);
    c->coded_sample_fmt[1] = 15;
    c->wordlength = avctx->bits_per_raw_sample = AV_RL32(settings + 16);
    c->coded_peak_bitrate = AV_RL32(settings + 20);
    c->substream_info = AV_RL32(settings + 24);
    c->num_substreams = AV_RL32(settings + 28);
    c->channel_arrangement = AV_RL32(settings + 32);
    if (truehd)
        c->channel_arrangement8 = AV_RL32(settings + 32);
    c->flags = AV_RL32(settings + 36);
    c->channel_occupancy = AV_RL32(settings + 40);
    c->summary_info = AV_RL32(settings + 44);
    c->ch2_presentation_mod = c->ch6_presentation_mod = c->ch8_presentation_mod = AV_RL32(settings + 48);
    c->thd_substream_info = AV_RL32(settings + 52);
    c->min_restart_interval = c->cur_restart_interval = AV_RL32(settings + 56);
    c->restart_intervals = 1;
    c->input_timing = -avctx->frame_size;
    c->num_channels = channels + 2;
    for (unsigned n = 0; n < c->num_substreams; ++n) {
        uint64_t first, last;
        av_assert0(vive_mlp_stream_range(channels, n, c->num_substreams, &first, &last));
        MLPSubstream *s = &c->s[n];
        s->b[0].seq_size = c->min_restart_interval + 1;
        s->restart_header.noisegen_seed = 0;
        s->restart_header.min_channel = first;
        s->restart_header.max_channel = s->restart_header.max_matrix_channel = last;
    }
    int ret = ff_lpc_init(&c->lpc_ctx, avctx->frame_size, MLP_MAX_LPC_ORDER, c->lpc_type);
    if (ret < 0)
        return ret;
    c->vive_arithmetic = vive_lpc_arithmetic(MLP_MAX_LPC_ORDER);
    ff_af_queue_init(avctx, &c->afq);
    ff_thread_once(&once, mlp_encode_init_static);
    return 0;
}
