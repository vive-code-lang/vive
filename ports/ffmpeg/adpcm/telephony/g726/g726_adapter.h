/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Adapted from FFmpeg libavcodec/g726.c, copyright 2004 Roman Shaposhnik. */
#ifdef VIVE_G726_LOCAL
#include VIVE_G726_LOCAL
#else
#include <g726_surface.h>
#endif

typedef struct G726Context {
    const AVClass *class;
    uint8_t state[84];
    int code_size;
    int little_endian;
} G726Context;

static av_cold void g726_reset(G726Context *c)
{
    vive_g726_reset(c->state, sizeof(c->state));
}

#if CONFIG_ADPCM_G726_ENCODER || CONFIG_ADPCM_G726LE_ENCODER
static int g726_encode_frame(AVCodecContext *avctx, AVPacket *avpkt,
                             const AVFrame *frame, int *got_packet)
{
    G726Context *c = avctx->priv_data;
    uint64_t size, tail;
    int ret;

    if (!vive_g726_size(frame->nb_samples, c->code_size, 1, &size, &tail) || size > INT_MAX)
        return AVERROR_INVALIDDATA;
    if ((ret = ff_get_encode_buffer(avctx, avpkt, size, 0)) < 0)
        return ret;
    if (!vive_g726_encode(c->state, sizeof(c->state), frame->data[0],
                          (size_t)frame->nb_samples * 2, avpkt->data, avpkt->size,
                          c->code_size, c->little_endian, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    *got_packet = 1;
    return 0;
}
#endif

#if CONFIG_ADPCM_G726_DECODER || CONFIG_ADPCM_G726LE_DECODER
static int g726_decode_frame(AVCodecContext *avctx, AVFrame *frame,
                             int *got_frame, AVPacket *avpkt)
{
    G726Context *c = avctx->priv_data;
    uint64_t samples, tail;
    int ret;

    if (!vive_g726_size(avpkt->size, c->code_size, 0, &samples, &tail) || samples > INT_MAX)
        return AVERROR_INVALIDDATA;
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (!vive_g726_decode(c->state, sizeof(c->state), avpkt->data, avpkt->size,
                          frame->data[0], (size_t)samples * 2, c->code_size,
                          c->little_endian, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    if (tail)
        av_log(avctx, AV_LOG_ERROR, "Frame invalidly split, missing parser?\n");
    *got_frame = 1;
    return avpkt->size;
}
#endif
