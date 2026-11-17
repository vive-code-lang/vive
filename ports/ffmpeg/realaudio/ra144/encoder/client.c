/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"

typedef struct Probe { int fail_at, calls; AVPacket *retained; } Probe;

static int allocate(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    Probe *p = ctx->opaque;
    return ++p->calls == p->fail_at ? AVERROR(ENOMEM) : avcodec_default_get_encode_buffer(ctx, pkt, flags);
}

static void log_line(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_DEBUG) vfprintf(stderr, fmt, args);
}

static void dump(char kind, AVPacket *p)
{
    printf("%c %"PRId64" %"PRId64" %"PRId64" %d %d ", kind, p->pts, p->dts, p->duration, p->flags, p->size);
    for (int i = 0; i < p->size; i++) printf("%02x", p->data[i]);
    for (int i = 0; i < p->side_data_elems; i++) {
        AVPacketSideData s = p->side_data[i];
        printf(" %d=", s.type);
        for (size_t j = 0; j < s.size; j++) printf("%02x", s.data[j]);
    }
    putchar('\n');
}

int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    int num = atoi(argv[1]), den = atoi(argv[2]), stamp = atoi(argv[3]);
    if (atoi(argv[5])) av_force_cpu_flags(0);
    if (fesetround((int[]){FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO}[atoi(argv[6])])) return 2;
    av_log_set_callback(log_line);
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_RA_144);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    Probe p = {.fail_at = atoi(argv[4])};
    if (!ctx || !packet || !codec) return 2;
    ctx->opaque = &p;
    ctx->get_encode_buffer = allocate;
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    ctx->sample_rate = 8000;
    av_channel_layout_default(&ctx->ch_layout, 1);
    ctx->time_base = (AVRational){num,den};
    int ret = avcodec_open2(ctx, codec, NULL);
    printf("open %d %d %d %"PRId64"\n", ret, ctx->frame_size, ctx->initial_padding, ctx->bit_rate);
    if (ret < 0) return 2;
    for (int i = 0, drains = 0; drains < 2; i++) {
        int16_t pcm[160];
        size_t n = fread(pcm, sizeof(*pcm), 160, stdin);
        AVFrame *frame = NULL;
        if (n) {
            frame = av_frame_alloc();
            if (!frame) return 2;
            frame->format = ctx->sample_fmt;
            frame->sample_rate = ctx->sample_rate;
            frame->nb_samples = n;
            av_channel_layout_default(&frame->ch_layout, 1);
            if (av_frame_get_buffer(frame, 0) < 0) return 2;
            memcpy(frame->data[0], pcm, n * sizeof(*pcm));
            int64_t pos = (int64_t)i * 160;
            if (stamp == 1) pos -= 960;
            if (stamp == 2) pos = i % 4 == 1 ? 320 : (i % 4) * 90;
            if (stamp == 3) pos += INT64_C(1) << 39;
            frame->pts = stamp == 4 || (stamp == 2 && i % 4 == 0) ? AV_NOPTS_VALUE :
                av_rescale_q(pos, (AVRational){1,8000}, ctx->time_base);
        } else drains++;
        printf("send %d %d\n", i, avcodec_send_frame(ctx, frame));
        av_frame_free(&frame);
        while ((ret = avcodec_receive_packet(ctx, packet)) >= 0) {
            dump('P', packet);
            if (!p.retained) p.retained = av_packet_clone(packet);
            av_packet_unref(packet);
        }
        printf("receive %d\n", ret);
    }
    avcodec_free_context(&ctx);
    if (p.retained) dump('R', p.retained);
    av_packet_free(&p.retained);
    av_packet_free(&packet);
}
