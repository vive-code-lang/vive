/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_ADPCM_LOCAL
#include VIVE_ADPCM_LOCAL
#else
#include <adpcm_surface.h>
#endif

static int vive_yamaha_frame(AVCodecContext *avctx, AVFrame *frame,
                             int *got_frame, AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int planar = avctx->codec_id == AV_CODEC_ID_ADPCM_AICA;
    uint64_t samples, used;
    int ret;

    if (!vive_yamaha_packet(packet->size, channels, planar, &samples, &used)) {
        av_log(avctx, AV_LOG_ERROR, "invalid number of samples in packet\n");
        return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (!used) {
        av_log(avctx, AV_LOG_ERROR, "Nothing consumed\n");
        return AVERROR_INVALIDDATA;
    }
    for (int lane = 0; lane < channels; lane++) {
        ADPCMChannelStatus *s = &ctx->status[lane];
        uint8_t *dst = frame->extended_data[planar ? lane : 0];
        size_t bytes = samples * sizeof(int16_t) * (planar ? 1 : channels);
        uint64_t last, step;
        if (!vive_yamaha_plane(packet->data, used, dst, bytes, channels, lane, planar,
                               HAVE_BIGENDIAN, samples, (uint16_t)s->predictor, s->step,
                               &last, &step))
            return AVERROR_INVALIDDATA;
        s->predictor = (int16_t)last;
        s->step = step;
    }
    *got_frame = 1;
    return used;
}
