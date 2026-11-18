/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"

typedef struct Control {
    uint32_t seed;
    int fail, grants;
} Control;

static uint32_t next(Control *control)
{
    control->seed = control->seed * 1664525 + 1013904223;
    return control->seed;
}

static void log_message(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING)
        vfprintf(stderr, format, args);
}

static int get_pcm(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Control *c = ctx->opaque;
    return ++c->grants == c->fail ? AVERROR(ENOMEM) : avcodec_default_get_buffer2(ctx, frame, flags);
}

static void decoded(AVFrame *f, const char *label)
{
    printf("%s %d %d %d %d %"PRId64" %"PRId64" ", label, f->format, f->nb_samples,
           f->ch_layout.nb_channels, f->sample_rate, f->pts, f->duration);
    for (int i = 0; i < f->nb_samples; i++)
        printf("%04x", (uint16_t)((int16_t *)f->data[0])[i]);
    putchar('\n');
}

static void receive_frames(AVCodecContext *ctx, AVFrame *frame, AVFrame **held)
{
    int ret;
    while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
        decoded(frame, "frame");
        if (!*held)
            *held = av_frame_clone(frame);
        av_frame_unref(frame);
    }
    printf("receive %d\n", ret);
}

static void decoder(AVCodecContext *ctx, Control *c)
{
    const int sizes[] = { 20, 20, 19, 20, 40, 21, 20, 60, 39, 20, 20, 40 };
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *packet = av_packet_alloc();
    for (int step = 0; step < 90; step++) {
        if (step == 19 || step == 42) {
            avcodec_flush_buffers(ctx);
            puts("flush");
        }
        int n = sizes[step % (sizeof(sizes) / sizeof(*sizes))];
        if (av_new_packet(packet, n) < 0) exit(2);
        for (int i = 0; i < n; i++)
            packet->data[i] = step < 2 ? 0 : (step % 9 ? next(c) >> 24 : 255);
        packet->pts = 1000 + step * 320;
        packet->duration = n / 20 * 160;
        int ret = avcodec_send_packet(ctx, packet);
        printf("send %d %d %d\n", step, n, ret);
        av_packet_unref(packet);
        receive_frames(ctx, frame, &held);
    }
    printf("drain %d\n", avcodec_send_packet(ctx, NULL));
    receive_frames(ctx, frame, &held);
    avcodec_free_context(&ctx);
    if (held) decoded(held, "held");
    av_frame_free(&held);
    av_frame_free(&frame);
    av_packet_free(&packet);
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    Control control = { .seed = strtoul(argv[1], NULL, 10), .fail = atoi(argv[2]) };
    if (atoi(argv[3])) av_force_cpu_flags(0);
    av_log_set_callback(log_message);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_RA_144);
    if (!codec) return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx) return 2;
    ctx->opaque = &control;
    ctx->sample_rate = 8000;
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    ctx->time_base = (AVRational){1, atoi(argv[4])};
    ctx->pkt_timebase = ctx->time_base;
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    ctx->get_buffer2 = get_pcm;
    int rc = avcodec_open2(ctx, codec, NULL);
    printf("open %d %d %d %"PRId64" %d\n", rc, ctx->frame_size, ctx->initial_padding,
           ctx->bit_rate, ctx->sample_fmt);
    if (rc >= 0) decoder(ctx, &control);
    else avcodec_free_context(&ctx);
    return 0;
}
