/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static int refuse;

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0) {
        int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
        for (int plane = 0; plane < planes; plane++)
            memset(frame->extended_data[plane], 0xa5, frame->linesize[0]);
    }
    return ret;
}

static void number(int64_t value)
{
    uint8_t bytes[8];
    AV_WL64(bytes, value);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static void record(AVFrame *frame)
{
    int channels = frame->ch_layout.nb_channels;
    int planar = av_sample_fmt_is_planar(frame->format);
    number(frame->nb_samples);
    number(frame->format);
    number(frame->pts);
    for (int i = 0; i < frame->nb_samples; i++) {
        for (int ch = 0; ch < channels; ch++) {
            int16_t *pcm = (int16_t *)frame->extended_data[planar ? ch : 0];
            uint8_t bytes[2];
            AV_WL16(bytes, pcm[planar ? i : i * channels + ch]);
            fwrite(bytes, 1, sizeof(bytes), stdout);
        }
    }
}

static int exercise(enum AVCodecID id, int channels)
{
    const AVCodec *codec = avcodec_find_decoder(id);
    if (!codec)
        return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    ctx->sample_rate = 32000;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->get_buffer2 = get_buffer;
    int ret = avcodec_open2(ctx, codec, NULL);
    number(id); number(channels); number(ret);
    int valid = channels == 1 || channels == 2;
    int seen = 0;
    if (valid != (ret == 0))
        return 2;
    if (valid) {
        const int sizes[] = {2, 1, 3, 64, 255, 256, 9, 36, 257, 2};
        for (int k = 0; k < sizeof(sizes) / sizeof(*sizes); k++) {
            if (k == 9) avcodec_flush_buffers(ctx);
            if (av_new_packet(pkt, sizes[k]) < 0) return 3;
            for (int j = 0; j < sizes[k]; j++)
                pkt->data[j] = k == 3 ? 0x77 : k == 4 ? 0xff :
                               29 + 157 * j + 53 * (k == 9 ? 0 : k);
            pkt->pts = k + 100;
            refuse = k == 6;
            ret = avcodec_send_packet(ctx, pkt);
            av_packet_unref(pkt);
            number(sizes[k]); number(ret);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                record(frame);
                if (!held && !(held = av_frame_clone(frame))) return 4;
                seen++;
                av_frame_unref(frame);
            }
            number(ret);
        }
        number(avcodec_send_packet(ctx, NULL));
        number(avcodec_receive_frame(ctx, frame));
    }
    avcodec_free_context(&ctx);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    if (held) {
        record(held);
        av_frame_free(&held);
    }
    return valid && seen < 5;
}

int main(void)
{
    const enum AVCodecID codecs[] = {AV_CODEC_ID_ADPCM_YAMAHA, AV_CODEC_ID_ADPCM_AICA};
    for (int mode = 0; mode < 2; mode++)
        for (int ch = 0; ch <= 3; ch++) {
            int ret = exercise(codecs[mode], ch);
            if (ret) return ret;
        }
    return ferror(stdout) != 0;
}
