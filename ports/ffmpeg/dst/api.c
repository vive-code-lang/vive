/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

typedef struct Allocation {
    int fill, refusal, count;
} Allocation;

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Allocation *a = ctx->opaque;
    if (++a->count == a->refusal)
        return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret < 0)
        return ret;
    int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
    for (int i = 0; i < planes; i++)
        memset(frame->extended_data[i], a->fill, frame->linesize[0]);
    return 0;
}

static void message(void *opaque, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING)
        vfprintf(stderr, fmt, args);
}

static void write_frame(FILE *pcm, const AVFrame *f, const char *event)
{
    int planar = av_sample_fmt_is_planar(f->format);
    int channels = f->ch_layout.nb_channels;
    printf("%s %s %d %d %d %"PRId64" %"PRId64"\n", event, av_get_sample_fmt_name(f->format),
           f->nb_samples, channels, f->sample_rate, f->pts, f->duration);
    if (av_get_packed_sample_fmt(f->format) != AV_SAMPLE_FMT_FLT)
        exit(2);
    for (int i = 0; i < f->nb_samples; i++)
        for (int ch = 0; ch < channels; ch++) {
            const uint8_t *p = planar ? f->extended_data[ch] + 4*i
                                      : f->extended_data[0] + 4*(i*channels + ch);
            uint32_t bits;
            uint8_t wire[4];
            memcpy(&bits, p, sizeof(bits));
            AV_WL32(wire, bits);
            if (fwrite(wire, sizeof(wire), 1, pcm) != 1)
                exit(2);
        }
}

static void receive(AVCodecContext *ctx, AVFrame *frame, AVFrame **held, FILE *pcm)
{
    int status;
    while ((status = avcodec_receive_frame(ctx, frame)) >= 0) {
        write_frame(pcm, frame, "frame");
        if (!*held)
            *held = av_frame_clone(frame);
        av_frame_unref(frame);
    }
    printf("receive %d\n", status);
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    if (!codec)
        return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *packet = av_packet_alloc();
    FILE *pcm = fopen(argv[6], "wb");
    if (!ctx || !frame || !packet || !pcm)
        return 2;
    Allocation control = {atoi(argv[4]), atoi(argv[5]), 0};
    av_log_set_callback(message);
    av_channel_layout_default(&ctx->ch_layout, atoi(argv[2]));
    ctx->sample_rate = atoi(argv[3]);
    ctx->pkt_timebase = (AVRational){1, ctx->sample_rate};
    ctx->opaque = &control;
    ctx->get_buffer2 = allocate;
    int status = avcodec_open2(ctx, codec, NULL);
    printf("open %d %d %d %d\n", status, ctx->sample_fmt, ctx->ch_layout.nb_channels, ctx->sample_rate);
    if (status >= 0) {
        uint8_t size_bytes[4];
        int n = 0;
        while (fread(size_bytes, 4, 1, stdin) == 1) {
            uint32_t size = AV_RL32(size_bytes);
            if (size == UINT32_MAX) {
                avcodec_flush_buffers(ctx);
                puts("flush");
                continue;
            }
            if (av_new_packet(packet, size) < 0 || fread(packet->data, 1, size, stdin) != size)
                return 2;
            packet->pts = 102 + 1000 * n++;
            status = avcodec_send_packet(ctx, packet);
            printf("send %d %u %d\n", n, size, status);
            av_packet_unref(packet);
            receive(ctx, frame, &held, pcm);
        }
        printf("drain %d\n", avcodec_send_packet(ctx, NULL));
        receive(ctx, frame, &held, pcm);
    }
    avcodec_free_context(&ctx);
    if (held)
        write_frame(pcm, held, "held");
    av_frame_free(&held);
    av_frame_free(&frame);
    av_packet_free(&packet);
    return fclose(pcm) ? 2 : 0;
}
