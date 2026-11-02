/* Time the registered encoder on three frames produced from the original r210 film. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

static uint64_t ns(clockid_t clock) {
    struct timespec now;
    clock_gettime(clock, &now);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 9) return 2;
    const int width = atoi(argv[1]), height = atoi(argv[2]), loops = atoi(argv[6]);
    const enum AVPixelFormat fmt = av_get_pix_fmt(argv[3]);
    const AVCodec *codec = avcodec_find_encoder_by_name("rawvideo");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frames[3] = {0};
    FILE *input = fopen(argv[5], "rb");
    FILE *output = !strcmp(argv[7], "-") ? NULL : fopen(argv[7], "wb");
    if (!input || !ctx || !packet || !codec || fmt == AV_PIX_FMT_NONE || loops < 1) return 3;
    ctx->width = width;
    ctx->height = height;
    ctx->pix_fmt = fmt;
    ctx->time_base = (AVRational){1, 25};
    ctx->thread_count = 1;
    if (strcmp(argv[4], "auto"))
        ctx->codec_tag = MKTAG(argv[4][0], argv[4][1], argv[4][2], argv[4][3]);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 4;
    const int size = av_image_get_buffer_size(fmt, width, height, 1);
    uint8_t *packed = av_malloc(size);
    if (!packed) return 5;
    for (int i = 0; i < 3; i++) {
        uint8_t *planes[4]; int lines[4];
        if (fread(packed, 1, size, input) != size ||
            av_image_fill_arrays(planes, lines, packed, fmt, width, height, 1) < 0) return 6;
        frames[i] = av_frame_alloc();
        if (!frames[i]) return 7;
        frames[i]->format = fmt; frames[i]->width = width; frames[i]->height = height;
        if (av_frame_get_buffer(frames[i], atoi(argv[8])) < 0) return 8;
        av_image_copy(frames[i]->data, frames[i]->linesize,
                      (const uint8_t **)planes, lines, fmt, width, height);
    }
    fclose(input);
    av_free(packed);
    uint64_t cpu = ns(CLOCK_PROCESS_CPUTIME_ID), wall = ns(CLOCK_MONOTONIC);
    uint64_t count = 0, sample = 0;
    for (int i = 0; i < loops; ++i) {
        AVFrame *frame = frames[i % 3];
        frame->pts = i;
        if (avcodec_send_frame(ctx, frame) < 0 || avcodec_receive_packet(ctx, packet) < 0 ||
            packet->size != size) return 9;
        if (output && fwrite(packet->data, 1, packet->size, output) != packet->size) return 10;
        sample += packet->data[i % packet->size];
        count += packet->size;
        av_packet_unref(packet);
    }
    wall = ns(CLOCK_MONOTONIC) - wall;
    cpu = ns(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    if (output) fclose(output);
    printf("{\"cpu_ns\":%" PRIu64 ",\"wall_ns\":%" PRIu64 ",\"packets\":%d,\"bytes\":%" PRIu64 ",\"sample\":%" PRIu64 "}\n",
           cpu, wall, loops, count, sample);
    for (int i = 0; i < 3; i++) av_frame_free(&frames[i]);
    avcodec_free_context(&ctx);
    av_packet_free(&packet);
    return 0;
}
