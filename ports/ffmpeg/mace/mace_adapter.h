/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MACE_LOCAL
#include VIVE_MACE_LOCAL
#else
#include <mace.h>
#endif

typedef struct MACEContext {
    uint8_t channel[2][10];
} MACEContext;

static av_cold int mace_decode_init(AVCodecContext *avctx)
{
    if (!vive_mace_channels(avctx->ch_layout.nb_channels))
        return AVERROR(EINVAL);
    avctx->sample_fmt = AV_SAMPLE_FMT_S16P;
    return 0;
}

static int mace_decode_frame(AVCodecContext *avctx, AVFrame *frame,
                             int *got_frame, AVPacket *packet)
{
    MACEContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int mode3 = avctx->codec_id == AV_CODEC_ID_MACE3;
    uint64_t used, samples, tail;
    int ret;

    if (!vive_mace_packet(packet->size, channels, mode3, &used, &samples, &tail) || samples > INT_MAX)
        return AVERROR_INVALIDDATA;
    if (tail) {
        av_log(avctx, AV_LOG_ERROR, "buffer size %d is odd\n", packet->size);
        if (tail == 2)
            return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    for (int i = 0; i < channels; i++) {
        if (!vive_mace_plane(packet->data, used, frame->extended_data[i], 2 * samples,
                             ctx->channel[i], sizeof(ctx->channel[i]), channels, i, mode3))
            return AVERROR_INVALIDDATA;
    }
    *got_frame = 1;
    return used;
}
