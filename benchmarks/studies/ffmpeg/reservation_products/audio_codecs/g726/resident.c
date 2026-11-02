#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static uint64_t ns(clockid_t id)
{
    struct timespec t;
    clock_gettime(id, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 2;
    int encode = !strcmp(argv[1], "encode");
    const AVCodec *codec = encode ? avcodec_find_encoder_by_name(argv[2]) : avcodec_find_decoder_by_name(argv[2]);
    unsigned count = strtoul(argv[3], NULL, 10);
    unsigned repeats = strtoul(argv[4], NULL, 10);
    FILE *tape = fopen(argv[5], "rb");
    FILE *gold = fopen(argv[6], "rb");
    AVFrame *frames[8] = {0};
    AVPacket *packets[8] = {0};
    AVFrame *outframe = av_frame_alloc();
    AVPacket *outpacket = av_packet_alloc();
    uint64_t cpu = 0, wall = 0, received = 0;
    if (!codec || !count || count > 8 || !repeats || !tape || !gold || !outframe || !outpacket)
        return 2;
    for (unsigned i = 0; i < count; ++i) {
        uint8_t head[4];
        if (fread(head, 1, 4, tape) != 4)
            return 3;
        unsigned bytes = AV_RB32(head);
        uint8_t *dest;
        if (encode) {
            AVFrame *f = frames[i] = av_frame_alloc();
            if (!f || bytes != 4096)
                return 3;
            f->format = AV_SAMPLE_FMT_S16;
            f->nb_samples = bytes / 2;
            f->sample_rate = 8000;
            av_channel_layout_default(&f->ch_layout, 1);
            if (av_frame_get_buffer(f, 0) < 0)
                return 3;
            dest = f->data[0];
        } else {
            packets[i] = av_packet_alloc();
            if (!packets[i] || bytes != 1024 || av_new_packet(packets[i], bytes) < 0)
                return 3;
            dest = packets[i]->data;
        }
        if (fread(dest, 1, bytes, tape) != bytes)
            return 3;
    }
    if (fgetc(tape) != EOF)
        return 3;
    for (unsigned round = 0; round <= repeats; ++round) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        if (!ctx)
            return 4;
        ctx->sample_rate = 8000;
        ctx->time_base = (AVRational){1, 8000};
        ctx->sample_fmt = AV_SAMPLE_FMT_S16;
        ctx->bit_rate = 32000;
        ctx->bits_per_coded_sample = 4;
        ctx->thread_count = 1;
        av_channel_layout_default(&ctx->ch_layout, 1);
        if (avcodec_open2(ctx, codec, NULL) < 0)
            return 4;
        uint64_t w0 = ns(CLOCK_MONOTONIC), c0 = ns(CLOCK_PROCESS_CPUTIME_ID);
        for (unsigned i = 0; i < count; ++i) {
            const uint8_t *result;
            size_t size;
            if (encode) {
                if (avcodec_send_frame(ctx, frames[i]) < 0 || avcodec_receive_packet(ctx, outpacket) < 0)
                    return 5;
                size = outpacket->size;
                result = outpacket->data;
            } else {
                if (avcodec_send_packet(ctx, packets[i]) < 0 || avcodec_receive_frame(ctx, outframe) < 0)
                    return 5;
                size = 2 * outframe->nb_samples;
                result = outframe->data[0];
            }
            if (!round) {
                uint8_t expected[4096];
                if (size > sizeof(expected) || fread(expected,1,size,gold) != size || memcmp(expected,result,size))
                    return 6;
                received += size;
            }
            av_frame_unref(outframe);
            av_packet_unref(outpacket);
        }
        uint64_t c1 = ns(CLOCK_PROCESS_CPUTIME_ID), w1 = ns(CLOCK_MONOTONIC);
        if (round) {
            cpu += c1 - c0;
            wall += w1 - w0;
        }
        avcodec_free_context(&ctx);
    }
    if (fgetc(gold) != EOF)
        return 6;
    for (unsigned i = 0; i < count; ++i) {
        av_frame_free(&frames[i]);
        av_packet_free(&packets[i]);
    }
    av_packet_free(&outpacket);
    av_frame_free(&outframe);
    fclose(tape);
    fclose(gold);
    printf("%u %u %llu %llu %llu\n", repeats, count, (unsigned long long)received,
           (unsigned long long)cpu, (unsigned long long)wall);
    return 0;
}
