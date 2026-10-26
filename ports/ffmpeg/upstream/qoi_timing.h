/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* In-process driver for FFmpeg's registered single-thread QOI codec. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"

static void require(int good, const char *operation)
{
    if (!good) { fprintf(stderr, "QOI timing driver failed: %s\n", operation); exit(1); }
}

static uint64_t now(void)
{
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC, &t) == 0, "clock_gettime");
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint8_t *read_file(const char *path, size_t *size)
{
    FILE *f = fopen(path, "rb");
    require(f != NULL && !fseek(f, 0, SEEK_END), "input open");
    long n = ftell(f);
    require(n > 0 && !fseek(f, 0, SEEK_SET), "input size");
    uint8_t *data = malloc((size_t)n);
    require(data != NULL && fread(data, 1, (size_t)n, f) == (size_t)n && !fclose(f), "input read");
    *size = (size_t)n;
    return data;
}

static void one(AVCodecContext *ctx, AVFrame *frame, AVPacket *packet, bool encode,
                unsigned ordinal, int width, int height, size_t expected)
{
    if (encode) {
        frame->pts = ordinal;
        require(avcodec_send_frame(ctx, frame) == 0 && avcodec_receive_packet(ctx, packet) == 0,
                "encode frame");
        require(packet->size > 0 && (expected == 0 || packet->size == expected), "packet size");
        av_packet_unref(packet);
    } else {
        packet->pts = ordinal;
        require(avcodec_send_packet(ctx, packet) == 0 && avcodec_receive_frame(ctx, frame) == 0,
                "decode packet");
        require(frame->format == AV_PIX_FMT_RGBA && frame->width == width && frame->height == height,
                "output format");
        av_frame_unref(frame);
    }
}

/* MODE W H RGBA_FILE CANONICAL_STOCK_QOI FRAMES */
int main(int argc, char **argv)
{
    require(argc == 7, "argument count");
    bool encode = strcmp(argv[1], "encode") == 0;
    require(encode || strcmp(argv[1], "decode") == 0, "mode");
    int width = atoi(argv[2]), height = atoi(argv[3]), count = atoi(argv[6]);
    size_t raw_size, encoded_size;
    uint8_t *raw = read_file(argv[4], &raw_size);
    uint8_t *encoded = read_file(argv[5], &encoded_size);
    require(width > 0 && height > 0 && count > 0 && raw_size == (size_t)width * height * 4, "geometry");
    const AVCodec *codec = encode ? avcodec_find_encoder(AV_CODEC_ID_QOI) : avcodec_find_decoder(AV_CODEC_ID_QOI);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    require(codec && ctx && frame && packet, "codec allocation");
    ctx->thread_count = 1; ctx->thread_type = 0;
    if (encode) {
        ctx->pix_fmt = frame->format = AV_PIX_FMT_RGBA;
        ctx->width = frame->width = width; ctx->height = frame->height = height;
        ctx->time_base = (AVRational){1, 25};
        require(av_frame_get_buffer(frame, 64) == 0, "input frame allocation");
        for (int y = 0; y < height; ++y)
            memcpy(frame->data[0] + y * frame->linesize[0], raw + (size_t)y * width * 4, (size_t)width * 4);
    } else {
        require(encoded_size <= INT32_MAX && av_new_packet(packet, (int)encoded_size) == 0, "input packet allocation");
        memcpy(packet->data, encoded, encoded_size);
    }
    require(avcodec_open2(ctx, codec, NULL) == 0, "codec open");

    /* One complete preflight checks every encoded byte or every decoded row.
       The clock measures only subsequent codec submissions and output release. */
    if (encode) {
        frame->pts = 0;
        require(avcodec_send_frame(ctx, frame) == 0 && avcodec_receive_packet(ctx, packet) == 0,
                "encode preflight");
        require(packet->size == encoded_size && !memcmp(packet->data, encoded, encoded_size),
                "encoded packet differs from independently prepared stock packet");
        av_packet_unref(packet);
    } else {
        require(avcodec_send_packet(ctx, packet) == 0 && avcodec_receive_frame(ctx, frame) == 0,
                "decode preflight");
        require(frame->format == AV_PIX_FMT_RGBA && frame->width == width && frame->height == height,
                "preflight format");
        for (int y = 0; y < height; ++y)
            require(!memcmp(frame->data[0] + y * frame->linesize[0], raw + (size_t)y * width * 4, (size_t)width * 4),
                    "decoded pixels differ from original input");
        av_frame_unref(frame);
    }
    for (int i = 1; i <= 3; ++i) one(ctx, frame, packet, encode, i, width, height, encoded_size);
    uint64_t start = now();
    for (int i = 0; i < count; ++i) one(ctx, frame, packet, encode, i + 4, width, height, encoded_size);
    uint64_t elapsed = now() - start;
    printf("%" PRIu64 "\n", elapsed);
    avcodec_free_context(&ctx); av_frame_free(&frame); av_packet_free(&packet);
    free(raw); free(encoded);
}
