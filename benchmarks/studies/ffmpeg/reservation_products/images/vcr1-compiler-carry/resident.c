#include <unistd.h>
/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"

enum { WIDTH = 176, HEIGHT = 144, FRAMES = 128, WIRE = 16016, IMAGE = WIDTH * HEIGHT * 9 / 8 };

static int64_t nanos(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts))
        return -1;
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    int passes = atoi(argv[1]);
    FILE *source = fopen(argv[2], "rb");
    const AVCodec *codec = avcodec_find_decoder_by_name("vcr1");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packets[FRAMES] = {0};
    uint8_t *output = av_malloc(FRAMES * IMAGE);
    if (passes <= 0 || !source || !codec || !ctx || !frame || !output)
        return 2;
    ctx->width = WIDTH;
    ctx->height = HEIGHT;
    ctx->thread_count = 1;
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;
    for (int i = 0; i < FRAMES; i++) {
        packets[i] = av_packet_alloc();
        if (!packets[i] || av_new_packet(packets[i], WIRE) < 0 ||
            fread(packets[i]->data, 1, WIRE, source) != WIRE)
            return 2;
    }
    if (fgetc(source) != EOF || fclose(source))
        return 2;
    struct timespec cp0,cp1; clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&cp0);
    int64_t before = nanos();
    for (int pass = 0; pass < passes; pass++) {
        for (int i = 0; i < FRAMES; i++) {
            if (avcodec_send_packet(ctx, packets[i]) < 0 || avcodec_receive_frame(ctx, frame) < 0)
                return 2;
            if (pass + 1 == passes &&
                av_image_copy_to_buffer(output + i * IMAGE, IMAGE, (const uint8_t *const *)frame->data,
                                        frame->linesize, frame->format, WIDTH, HEIGHT, 1) != IMAGE)
                return 2;
            av_frame_unref(frame);
        }
    }
    int64_t elapsed = nanos() - before; clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&cp1);
    int64_t cpu=(cp1.tv_sec-cp0.tv_sec)*INT64_C(1000000000)+cp1.tv_nsec-cp0.tv_nsec;
    if (elapsed <= 0 || fwrite(output, 1, FRAMES * IMAGE, stdout) != FRAMES * IMAGE)
        return 2;
    fprintf(stderr, "resident_ns=%lld cpu_ns=%lld frames=%d pid=%ld\n", (long long)elapsed, (long long)cpu, passes * FRAMES, (long)getpid());
    av_free(output);
    for (int i = 0; i < FRAMES; i++)
        av_packet_free(&packets[i]);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
