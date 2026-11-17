/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"

static uint32_t random_word(uint32_t *state)
{
    return *state = *state * 1664525u + 1013904223u;
}

static void bytes(const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        printf("%02x", p[i]);
    putchar('\n');
}

static int frames(unsigned profile, unsigned direction)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_COMFORT_NOISE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    if (!codec || !ctx || !frame || !packet || avcodec_open2(ctx, codec, NULL) < 0)
        return 1;
    static const uint8_t lengths[] = {1, 2, 11, 13, 15, 8, 6, 13, 1, 4, 13, 12, 13, 13, 13, 13, 13, 13};
    uint32_t random = 3817;
    for (unsigned step = 0; step < sizeof(lengths); ++step) {
        int len = lengths[step];
        if (step == 7 || step >= 12) avcodec_flush_buffers(ctx);
        if (av_new_packet(packet, len) < 0) return 1;
        packet->pts = step * 640;
        packet->data[0] = step == 8 ? 255 : step == 0 || step == 10 || step >= 12 ? 0 : step * 3;
        for (int j = 1; j < len; ++j) {
            uint8_t v = random_word(&random) >> 24;
            packet->data[j] = step == 3 ? 127 : step == 5 ? 128 : step == 10 ? v & 7 :
                step == 12 ? 0 : step == 13 ? 255 : step == 14 ? (j & 1 ? 255 : 0) :
                step == 15 ? 254 : step == 16 ? 1 : v;
        }
        if (step == 6 || step == 9) {
            uint8_t *skip = av_packet_new_side_data(packet, AV_PKT_DATA_SKIP_SAMPLES, 10);
            if (!skip) return 1;
            AV_WL32(skip, step == 6 ? 7100 : 43);
        }
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        int sent = avcodec_send_packet(ctx, packet);
        int got = avcodec_receive_frame(ctx, frame);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        printf("decode %u %u %u %d %d %x", profile, direction, step, sent, got, flags);
        if (!got) {
            printf(" %d %d %d %d %" PRId64 " ", frame->format, frame->sample_rate,
                   frame->ch_layout.nb_channels, frame->nb_samples, frame->pts);
            bytes(frame->data[0], frame->nb_samples * sizeof(int16_t));
            av_frame_unref(frame);
        } else {
            putchar('\n');
        }
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}

static int packets(unsigned profile, unsigned direction)
{
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_COMFORT_NOISE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    if (!codec || !ctx || !packet) return 1;
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    ctx->sample_rate = 8000;
    ctx->time_base = (AVRational){1,8000};
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    if (avcodec_open2(ctx, codec, NULL) < 0) return 1;
    uint32_t s = 724;
    for (int pattern = 0; pattern < 11; ++pattern) {
        AVFrame *f = av_frame_alloc();
        if (!f) return 1;
        f->nb_samples = pattern == 10 ? 7 : 640;
        f->sample_rate = ctx->sample_rate;
        f->format = ctx->sample_fmt;
        f->ch_layout = ctx->ch_layout;
        f->pts = pattern * 640;
        if (av_frame_get_buffer(f, 0) < 0) return 1;
        int16_t *pcm = (int16_t *)f->data[0];
        for (int i = 0; i < f->nb_samples; ++i) {
            int16_t x = random_word(&s) >> 16;
            pcm[i] = pattern == 0 ? 0 : pattern == 1 ? 1 : pattern == 2 ?
                (i & 1 ? -32768 : 32767) : pattern == 3 ? (i == 42 ? 25000 : 0) :
                pattern == 4 ? i * 37 - 12000 : x / (pattern - 3);
        }
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        int sent = avcodec_send_frame(ctx, f);
        int got = avcodec_receive_packet(ctx, packet);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        printf("encode %u %u %d %d %d %x", profile, direction, pattern, sent, got, flags);
        if (!got) {
            printf(" %" PRId64 " %d ", packet->pts, packet->size);
            bytes(packet->data, packet->size);
            av_packet_unref(packet);
        } else {
            putchar('\n');
        }
        av_frame_free(&f);
    }
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    return 0;
}

int main(void)
{
    const int directions[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned cpu = 0; cpu < 2; ++cpu) {
        av_force_cpu_flags(cpu ? 0 : -1);
        for (unsigned d = 0; d < 4; ++d) {
            if (fesetround(directions[d]) || frames(cpu,d) || packets(cpu,d)) return 1;
        }
    }
    return ferror(stdout) ? 1 : 0;
}
