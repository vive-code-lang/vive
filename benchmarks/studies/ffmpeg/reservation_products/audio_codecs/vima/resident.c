/* Time actual AVCodec frames after an unclocked, byte-for-byte PCM comparison. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static uint64_t ns(clockid_t clock)
{
    struct timespec t;
    clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    unsigned count = strtoul(argv[1], NULL, 10), runs = strtoul(argv[2], NULL, 10);
    FILE *tape = fopen(argv[3], "rb"), *gold = fopen(argv[4], "rb");
    const AVCodec *codec = avcodec_find_decoder_by_name("adpcm_vima");
    AVPacket *packets[16] = { 0 };
    AVFrame *frame = av_frame_alloc();
    uint64_t cpu = 0, wall = 0, samples = 0;
    if (!codec || !frame || !tape || !gold || !count || count > 16 || !runs)
        return 2;
    for (unsigned i = 0; i < count; ++i) {
        uint8_t head[4];
        packets[i] = av_packet_alloc();
        if (!packets[i] || fread(head, 1, 4, tape) != 4)
            return 3;
        unsigned size = AV_RB32(head);
        if (av_new_packet(packets[i], size) < 0 || fread(packets[i]->data, 1, size, tape) != size)
            return 3;
    }
    /* The unclocked pass checks every sample. Each replay starts with fresh history. */
    for (unsigned round = 0; round <= runs; ++round) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        if (!ctx)
            return 4;
        av_channel_layout_default(&ctx->ch_layout, 2);
        ctx->sample_rate = 22050;
        ctx->thread_count = 1;
        if (avcodec_open2(ctx, codec, NULL) < 0)
            return 4;
        uint64_t w0 = ns(CLOCK_MONOTONIC), c0 = ns(CLOCK_PROCESS_CPUTIME_ID);
        for (unsigned i = 0; i < count; ++i) {
            if (avcodec_send_packet(ctx, packets[i]) < 0 || avcodec_receive_frame(ctx, frame) < 0 || frame->format != AV_SAMPLE_FMT_S16)
                return 4;
            if (!round) {
                samples += frame->nb_samples;
                size_t bytes = 2U * frame->nb_samples * frame->ch_layout.nb_channels;
                unsigned char *expected = malloc(bytes);
                if (!expected || fread(expected, 1, bytes, gold) != bytes ||
                    memcmp(expected, frame->extended_data[0], bytes))
                    return 5;
                free(expected);
            }
            av_frame_unref(frame);
        }
        uint64_t c1 = ns(CLOCK_PROCESS_CPUTIME_ID), w1 = ns(CLOCK_MONOTONIC);
        if (round) {
            cpu += c1 - c0;
            wall += w1 - w0;
        }
        avcodec_free_context(&ctx);
    }
    for (unsigned i = 0; i < count; ++i)
        av_packet_free(&packets[i]);
    av_frame_free(&frame);
    fclose(tape);
    fclose(gold);
    printf("%u %u %llu %llu %llu\n", runs, count, (unsigned long long)samples,
           (unsigned long long)cpu, (unsigned long long)wall);
    return 0;
}
