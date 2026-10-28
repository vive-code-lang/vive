/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static int refuse;
static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void number(int64_t value)
{
    uint8_t b[8];
    AV_WL64(b, value);
    fwrite(b, 1, sizeof(b), stdout);
}

static void record(const AVFrame *frame)
{
    number(frame->nb_samples);
    number(frame->format);
    number(frame->pts);
    for (int i = 0; i < frame->ch_layout.nb_channels; i++)
        fwrite(frame->extended_data[i], sizeof(int16_t), frame->nb_samples, stdout);
}

int main(void)
{
    static const int sizes[] = {1, 2, 3, 7, 20, 13, 4, 1, 97};
    for (int mode = 0; mode < 2; mode++) {
        for (int channels = 0; channels <= 3; channels++) {
            const AVCodec *decoder = avcodec_find_decoder(mode ? AV_CODEC_ID_MACE3 : AV_CODEC_ID_MACE6);
            AVCodecContext *ctx = avcodec_alloc_context3(decoder);
            AVPacket *pkt = av_packet_alloc();
            AVFrame *frame = av_frame_alloc(), *held = NULL;
            int ret;
            ctx->sample_rate = 44100;
            av_channel_layout_default(&ctx->ch_layout, channels);
            ctx->get_buffer2 = get_buffer;
            ret = avcodec_open2(ctx, decoder, NULL);
            number(mode); number(channels); number(ret);
            if (ret == 0) {
                for (int k = 0; k < sizeof(sizes)/sizeof(*sizes); k++) {
                    if (av_new_packet(pkt, sizes[k]) < 0) return 1;
                    for (int j = 0; j < pkt->size; j++) pkt->data[j] = 19 + 41 * k + 197 * j;
                    pkt->pts = 1000+k;
                    refuse = k == 4;
                    ret = avcodec_send_packet(ctx, pkt);
                    av_packet_unref(pkt);
                    number(sizes[k]); number(ret);
                    while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                        record(frame);
                        if (!held && !(held = av_frame_clone(frame))) return 2;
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
                number(av_buffer_get_ref_count(held->buf[0]));
                record(held);
                av_frame_free(&held);
            }
        }
    }
    return ferror(stdout) != 0;
}
