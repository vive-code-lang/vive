/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_mpa_header_fields.h"
#include "vive_mpa_packet_host.h"

typedef struct ViveMpaFrameJob {
    ViveMpaPacketHost host;
    AVCodecContext *avctx;
    AVFrame *frame;
} ViveMpaFrameJob;

static void mpa_regular_report(ViveMpaPacketHost *host, unsigned reason, int detail)
{
    static const struct { int level; const char *text; } messages[] = {
        { AV_LOG_DEBUG, "discarding ID3 tag\n" },
        { AV_LOG_ERROR, "Header missing\n" },
        { AV_LOG_DEBUG, "incorrect frame size - multiple frames in buffer?\n" },
        { AV_LOG_ERROR, "Error while decoding MPEG audio frame.\n" },
    };
    av_log(((ViveMpaFrameJob *)host)->avctx, messages[reason].level, "%s", messages[reason].text);
}

static int mpa_regular_bind(ViveMpaPacketHost *host, unsigned member, unsigned cap,
                            unsigned nominal, const uint8_t *fields)
{
    AVCodecContext *avctx = ((ViveMpaFrameJob *)host)->avctx;
    MPADecodeContext *s = avctx->priv_data;
    vive_mpa_assign_header((MPADecodeHeader *)s, (const ViveMpaFields *)fields, nominal);
    if (nominal) {
        av_channel_layout_uninit(&avctx->ch_layout);
        av_channel_layout_default(&avctx->ch_layout, s->nb_channels);
        if (!avctx->bit_rate)
            avctx->bit_rate = s->bit_rate;
    } else {
        s->frame_size = -1;
    }
    return s->bit_rate;
}

static int mpa_regular_decode(ViveMpaPacketHost *host, unsigned member, unsigned plane,
                              unsigned channels, const uint8_t *src, size_t size)
{
    ViveMpaFrameJob *job = (ViveMpaFrameJob *)host;
    MPADecodeContext *s = job->avctx->priv_data;
    s->frame = job->frame;
    return mp_decode_frame(s, NULL, src, size);
}

static int decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    static const ViveMpaPacketOps ops = { mpa_regular_report, mpa_regular_bind, mpa_regular_decode };
    ViveMpaFrameJob job = { { &ops }, avctx, frame };
    MPADecodeContext *s = avctx->priv_data;
    ViveMpaFields fields;
    uint64_t status, outcome;
    if (!vive_mpa_packet_regular((uintptr_t)&job, packet->data, packet->size, (uint8_t *)&fields,
                                 sizeof(fields), &status, &outcome))
        return AVERROR_EXTERNAL;
    if (outcome) {
        *got = outcome == 1;
        if (*got) {
            frame->nb_samples = avctx->frame_size;
            if (avctx->codec_id != AV_CODEC_ID_AHX)
                avctx->sample_rate = s->sample_rate;
        }
        if ((int64_t)status >= 0)
            s->frame_size = 0;
    }
    return (int)status;
}
