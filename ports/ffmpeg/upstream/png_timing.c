/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"

static void require(int success, const char *operation)
{
    if (!success) {
        fprintf(stderr, "PNG decode timing failed: %s\n", operation);
        exit(1);
    }
}

static uint8_t *load(const char *path, size_t *size)
{
    FILE *f = fopen(path, "rb");
    require(f && !fseek(f, 0, SEEK_END), "open input");
    long n = ftell(f);
    require(n > 0 && !fseek(f, 0, SEEK_SET), "measure input");
    uint8_t *data = malloc((size_t)n);
    require(data && fread(data, 1, (size_t)n, f) == (size_t)n && !fclose(f), "read input");
    *size = (size_t)n;
    return data;
}

static uint64_t now(void)
{
    struct timespec t;
    require(!clock_gettime(CLOCK_MONOTONIC, &t), "monotonic clock");
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void decode(AVCodecContext *ctx, AVPacket *packet, AVFrame *frame)
{
    require(avcodec_send_packet(ctx, packet) == 0 &&
            avcodec_receive_frame(ctx, frame) == 0, "registered PNG decode");
}

int main(int argc, char **argv)
{
    require(argc == 6, "width height original.rgba packet.png repetitions");
    int w = atoi(argv[1]), h = atoi(argv[2]), n = atoi(argv[5]);
    size_t raw_len, pkt_len;
    uint8_t *raw = load(argv[3], &raw_len), *encoded = load(argv[4], &pkt_len);
    require(w > 0 && h > 0 && n > 0 && raw_len == (size_t)w * h * 4 && pkt_len <= INT32_MAX,
            "corpus geometry");

    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_PNG);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    require(codec && ctx && packet && frame && !av_new_packet(packet, (int)pkt_len), "allocate codec");
    memcpy(packet->data, encoded, pkt_len);
    ctx->thread_count = 1;
    ctx->thread_type = 0;
    require(!avcodec_open2(ctx, codec, NULL), "open decoder");

    decode(ctx, packet, frame);
    require(frame->format == AV_PIX_FMT_RGBA && frame->width == w && frame->height == h, "frame geometry");
    for (int y = 0; y < h; ++y)
        require(!memcmp(frame->data[0] + y * frame->linesize[0], raw + (size_t)y * w * 4, (size_t)w * 4),
                "decoded RGBA differs from input");
    av_frame_unref(frame);
    for (int i = 0; i < 3; ++i) {
        decode(ctx, packet, frame);
        av_frame_unref(frame);
    }
    uint64_t start = now();
    for (int i = 0; i < n; ++i) {
        decode(ctx, packet, frame);
        av_frame_unref(frame);
    }
    printf("%" PRIu64 "\n", now() - start);
    avcodec_free_context(&ctx);
    av_packet_free(&packet);
    av_frame_free(&frame);
    free(raw);
    free(encoded);
}
