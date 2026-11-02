// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef __APPLE__
#define _POSIX_C_SOURCE 200809L
#endif
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/frame.h"

static uint64_t ns(clockid_t clock_id) {
    struct timespec t;
    if (clock_gettime(clock_id, &t) != 0) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint8_t *load(const char *path, size_t *size) {
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END) != 0) abort();
    long extent = ftell(file);
    if (extent < 0 || fseek(file, 0, SEEK_SET) != 0) abort();
    *size = (size_t)extent;
    uint8_t *bytes = malloc(*size ? *size : 1);
    if (!bytes || fread(bytes, 1, *size, file) != *size) abort();
    fclose(file);
    return bytes;
}

static int decode(AVCodecContext *ctx, AVFrame *frame, AVPacket *packet,
                  const uint8_t *expected, size_t length) {
    if (avcodec_send_packet(ctx, packet) < 0 || avcodec_receive_frame(ctx, frame) < 0) return 0;
    if (expected) {
        if (frame->format != AV_PIX_FMT_ARGB || !(frame->flags & AV_FRAME_FLAG_LOSSLESS)
            || (size_t)frame->width * frame->height * 4 != length) return 0;
        size_t row = (size_t)frame->width * 4;
        for (int y = 0; y < frame->height; ++y)
            if (memcmp(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], expected + y * row, row)) return 0;
    }
    av_frame_unref(frame);
    return avcodec_receive_frame(ctx, frame) == AVERROR(EAGAIN);
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    size_t size, length = 0;
    uint8_t *source = load(argv[1], &size);
    const int refuse = strcmp(argv[2], "--refuse") == 0;
    uint8_t *gold = refuse ? NULL : load(argv[2], &length);
    unsigned calls = (unsigned)strtoul(argv[3], NULL, 10);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_WEBP);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    if (!codec || !ctx || !packet || !frame || size > INT32_MAX || av_new_packet(packet, (int)size) < 0) return 2;
    ctx->thread_count = 1;
    memcpy(packet->data, source, size);
    free(source);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    const int initial = decode(ctx, frame, packet, gold, length);
    if (refuse == initial) return 1;
    uint64_t wall = 0, cpu = 0;
    if (calls && !refuse) {
        for (int i = 0; i < 8; ++i) if (!decode(ctx, frame, packet, NULL, 0)) return 1;
        uint64_t begin_wall = ns(CLOCK_MONOTONIC_RAW), begin_cpu = ns(CLOCK_PROCESS_CPUTIME_ID);
        for (unsigned i = 0; i < calls; ++i) if (!decode(ctx, frame, packet, NULL, 0)) return 1;
        cpu = ns(CLOCK_PROCESS_CPUTIME_ID) - begin_cpu;
        wall = ns(CLOCK_MONOTONIC_RAW) - begin_wall;
        if (!decode(ctx, frame, packet, gold, length)) return 1;
    }
    printf("%d %d %u %" PRIu64 " %" PRIu64 "\n", ctx->width, ctx->height, calls, wall, cpu);
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    free(gold);
    return 0;
}
