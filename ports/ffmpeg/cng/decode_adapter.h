/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_CNG_DECODER_H
#define VIVE_AVCODEC_CNG_DECODER_H
#include <vive_cng.h>
#include <vive_celp/arithmetic.h>

typedef struct CNGContext {
    uint8_t control[3 * sizeof(uint32_t)];
    uint8_t rows[4 * 12 * sizeof(float)];
    uint8_t lfg[65 * sizeof(uint32_t)];
    uint8_t history[(640 + 12) * sizeof(float)];
    uint8_t excitation[640 * sizeof(float)];
    uint64_t schedule;
} CNGContext;

#define CNG_BYTES(field) (field), sizeof(field)

static av_cold int cng_decode_init(AVCodecContext *avctx)
{
    CNGContext *s = avctx->priv_data;
    uint8_t seed_block[64];
    avctx->sample_fmt = AV_SAMPLE_FMT_S16;
    av_channel_layout_uninit(&avctx->ch_layout);
    avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    avctx->sample_rate = 8000;
    avctx->frame_size = 640;
    s->schedule = VIVE_CELP_BLOCK_SCHEDULE;
    return vive_cng_decoder_seed(CNG_BYTES(s->lfg), CNG_BYTES(seed_block)) ?
           0 : AVERROR_INVALIDDATA;
}

static av_cold void cng_decode_flush(AVCodecContext *avctx)
{
    CNGContext *s = avctx->priv_data;
    vive_cng_decoder_flush(CNG_BYTES(s->control));
}

static int cng_decode_frame(AVCodecContext *avctx, AVFrame *frame,
                            int *got_frame_ptr, AVPacket *packet)
{
    CNGContext *s = avctx->priv_data;
    uint64_t invalid;
    if (!vive_cng_receive(packet->data, packet->size, CNG_BYTES(s->control),
                          CNG_BYTES(s->rows), avctx->internal->skip_samples, &invalid))
        return AVERROR_INVALIDDATA;
    if (invalid) {
        avctx->internal->skip_samples = 0;
        return AVERROR_INVALIDDATA;
    }
    if (!vive_cng_decode_signal(CNG_BYTES(s->control), CNG_BYTES(s->rows), CNG_BYTES(s->lfg),
                                CNG_BYTES(s->history), CNG_BYTES(s->excitation), s->schedule))
        return AVERROR_INVALIDDATA;
    frame->nb_samples = 640;
    int ret = ff_get_buffer(avctx, frame, 0);
    if (ret < 0)
        return ret;
    if (!vive_cng_decode_output(CNG_BYTES(s->history), frame->data[0],
                                frame->nb_samples * sizeof(int16_t), HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    *got_frame_ptr = 1;
    return packet->size;
}
#undef CNG_BYTES
#endif
