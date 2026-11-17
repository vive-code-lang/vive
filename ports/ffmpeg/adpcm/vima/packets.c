/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static int refuse;

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) return AVERROR(ENOMEM);
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void number(int32_t n)
{
    uint8_t bytes[4];
    AV_WL32(bytes, n);
    fwrite(bytes, 1, 4, stdout);
}

static void frame_record(const AVFrame *frame)
{
    number(frame->ch_layout.nb_channels);
    number(frame->nb_samples);
    number(frame->pts);
    number(frame->format);
    for (int i = 0; i < frame->nb_samples * frame->ch_layout.nb_channels; i++) {
        uint8_t pair[2];
        AV_WL16(pair, ((const int16_t *)frame->data[0])[i]);
        fwrite(pair, 1, 2, stdout);
    }
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_ADPCM_VIMA);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    uint8_t header[5];
    int index = 0, ret;

    if (!codec || !ctx || !frame || !pkt) return 1;
    ctx->sample_rate = 22050;
    ctx->get_buffer2 = allocate;
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    while (fread(header, 1, 5, stdin) == 5) {
        if (header[0] & 2) avcodec_flush_buffers(ctx);
        refuse = header[0] & 1;
        if (av_new_packet(pkt, AV_RL32(header + 1)) < 0) return 3;
        if (fread(pkt->data, 1, pkt->size, stdin) != pkt->size) return 4;
        pkt->pts = index++;
        number(avcodec_send_packet(ctx, pkt));
        av_packet_unref(pkt);
        ret = avcodec_receive_frame(ctx, frame);
        number(ret);
        number(ctx->ch_layout.nb_channels);
        if (ret == 0) {
            frame_record(frame);
            if (!held && !(held = av_frame_clone(frame))) return 5;
            av_frame_unref(frame);
            if (avcodec_receive_frame(ctx, frame) != AVERROR(EAGAIN)) return 6;
        }
    }
    number(avcodec_send_packet(ctx, NULL));
    number(avcodec_receive_frame(ctx, frame));
    avcodec_free_context(&ctx);
    if (!held) return 7;
    frame_record(held);
    av_frame_free(&held);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    return ferror(stdout) || ferror(stdin);
}
