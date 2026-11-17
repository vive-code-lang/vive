/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/samplefmt.h"

static int refuse;
static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void word(int64_t n)
{
    uint8_t bytes[8];
    AV_WL64(bytes, n);
    fwrite(bytes, sizeof(bytes), 1, stdout);
}

static void record(const AVFrame *f)
{
    int planar = av_sample_fmt_is_planar(f->format);
    int channels = f->ch_layout.nb_channels;
    int bytes = f->nb_samples * av_get_bytes_per_sample(f->format);
    word(f->nb_samples); word(f->sample_rate); word(channels); word(f->format);
    word(f->pts); word(f->flags);
    word(channels == 2 && f->data[0] == f->data[1]);
    for (int i = 0; i < (planar ? channels : 1); i++)
        fwrite(f->extended_data[i], planar ? bytes : bytes * channels, 1, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    uint8_t header[12];
    unsigned sequence = 0;
    ctx->get_buffer2 = get_buffer;
    ctx->thread_count = 1;
    av_opt_set_int(ctx->priv_data, "dual_mono_mode", atoi(argv[2]), 0);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    while (fread(header, sizeof(header), 1, stdin) == 1) {
        unsigned size = AV_RL32(header), extra = AV_RL32(header + 4), mono = header[8], op = header[9];
        int ret;
        if (op == 1) avcodec_flush_buffers(ctx);
        if (op != 3) {
            if (av_new_packet(packet, size) < 0) return 2;
            if (size && fread(packet->data, size, 1, stdin) != 1) return 2;
            if (extra) {
                uint8_t *data = av_packet_new_side_data(packet, AV_PKT_DATA_NEW_EXTRADATA, extra);
                if (!data || fread(data, extra, 1, stdin) != 1) return 2;
            }
            if (mono != 255) {
                uint8_t *data = av_packet_new_side_data(packet, AV_PKT_DATA_JP_DUALMONO, 1);
                if (!data) return 2;
                *data = mono;
            }
            packet->pts = sequence * 73;
        }
        refuse = op == 2;
        ret = avcodec_send_packet(ctx, op == 3 ? NULL : packet);
        av_packet_unref(packet);
        word(++sequence); word(ret);
        while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
            word(ret); record(frame);
            if (!held->data[0] && av_frame_ref(held, frame) < 0) return 2;
            av_frame_unref(frame);
        }
        word(ret); word(ctx->profile); word(ctx->sample_rate); word(ctx->frame_size);
        word(ctx->ch_layout.nb_channels);
    }
    if (held->data[0]) record(held);
    av_packet_free(&packet); av_frame_free(&held); av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return ferror(stdin) || ferror(stdout);
}
