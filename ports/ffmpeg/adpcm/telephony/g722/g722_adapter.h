/* SPDX-License-Identifier: LGPL-2.1-or-later */
/*
 * FFmpeg G.722 encoder/decoder
 * Copyright (c) CMU 1993 Computer Science, Speech Group
 *                        Chengxiang Lu and Alex Hauptmann
 * Copyright (c) 2005 Steve Underwood
 * Copyright (c) 2009 Kenan Gillet
 * Copyright (c) 2010 Martin Storsjo
 */
#ifdef VIVE_G722_LOCAL
#include VIVE_G722_LOCAL
#else
#include <g722_surface.h>
#endif

typedef struct G722Context {
    const AVClass *class;
    int bits_per_codeword;
    uint8_t state[164];
#ifdef VIVE_G722_ENCODER
    uint8_t *work;
    size_t work_size;
#endif
} G722Context;

#ifdef VIVE_G722_ENCODER
static av_cold int g722_encode_init(AVCodecContext *avctx)
{
    G722Context *c = avctx->priv_data;
    uint64_t frame, depth, work_size;
    if (!vive_g722_settings(avctx->frame_size, avctx->trellis, &frame, &depth, &work_size) ||
        !vive_g722_init(c->state, sizeof(c->state)))
        return AVERROR_BUG;
    if (avctx->frame_size && avctx->frame_size != (int)frame)
        av_log(avctx, AV_LOG_WARNING, "Requested frame size is not allowed. Using %d instead of %d\n",
               (int)frame, avctx->frame_size);
    if (avctx->trellis != (int)depth)
        av_log(avctx, AV_LOG_WARNING, "Requested trellis value is not allowed. Using %d instead of %d\n",
               (int)depth, avctx->trellis);
    avctx->frame_size = frame;
    avctx->trellis = depth;
    avctx->initial_padding = 22;
    c->work_size = work_size;
    if (work_size && !(c->work = av_malloc(work_size)))
        return AVERROR(ENOMEM);
    return 0;
}

static av_cold int g722_encode_close(AVCodecContext *avctx)
{
    G722Context *c = avctx->priv_data;
    av_freep(&c->work);
    return 0;
}

static int g722_encode_frame(AVCodecContext *avctx, AVPacket *pkt,
                             const AVFrame *frame, int *got_packet)
{
    G722Context *c = avctx->priv_data;
    size_t count = frame->nb_samples, pairs = count / 2, used = 0;
    int ret = ff_get_encode_buffer(avctx, pkt, (count + 1) / 2, 0);
    if (ret < 0)
        return ret;
    if (avctx->trellis && pairs) {
        if (!vive_g722_trellis(frame->data[0], 4 * pairs, pkt->data, pairs,
                               c->state, sizeof(c->state), c->work, c->work_size,
                               avctx->trellis, HAVE_BIGENDIAN))
            return AVERROR_INVALIDDATA;
        used = 2 * pairs;
    }
    if (used < count &&
        !vive_g722_encode(frame->data[0] + 2 * used, 2 * (count - used),
                          pkt->data + used / 2, pkt->size - used / 2,
                          c->state, sizeof(c->state), HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    if (frame->pts != AV_NOPTS_VALUE)
        pkt->pts = frame->pts - ff_samples_to_time_base(avctx, avctx->initial_padding);
    *got_packet = 1;
    return 0;
}
#else
static av_cold int g722_decode_init(AVCodecContext *avctx)
{
    G722Context *c = avctx->priv_data;
    av_channel_layout_uninit(&avctx->ch_layout);
    avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    avctx->sample_fmt = AV_SAMPLE_FMT_S16;
    if (!avctx->sample_rate)
        avctx->sample_rate = 16000;
    return vive_g722_init(c->state, sizeof(c->state)) ? 0 : AVERROR_BUG;
}

static int g722_decode_frame(AVCodecContext *avctx, AVFrame *frame,
                             int *got_frame, AVPacket *pkt)
{
    G722Context *c = avctx->priv_data;
    GetBitContext bits;
    int ret;
    frame->nb_samples = 2 * pkt->size;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if ((ret = init_get_bits8(&bits, pkt->data, pkt->size)) < 0)
        return ret;
    if (!vive_g722_decode(pkt->data, pkt->size, frame->data[0], 2u * frame->nb_samples,
                          c->state, sizeof(c->state), c->bits_per_codeword, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    *got_frame = 1;
    return pkt->size;
}
#endif
