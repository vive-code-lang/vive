/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#define main webp_bench_main
#include "webp_bench.c"
#undef main
#include "sample_pc.h"

int main(int argc, char **argv)
{
    av_assert0(argc == 5);
    int repetitions = atoi(argv[2]), interval = atoi(argv[3]);
    const AVCodec *codec = avcodec_find_decoder_by_name("webp");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = load_image(argv[1]);
    av_assert0(repetitions > 0 && interval > 0 && codec && ctx && frame);
    ctx->thread_count = 1;
    av_assert0(avcodec_open2(ctx, codec, NULL) == 0);
    AVAdler check = picture(ctx, packet, frame, 1);
    timer_t timer = sample_begin(interval);
    for (int i = 0; i < repetitions; i++)
        picture(ctx, packet, frame, 0);
    av_assert0(timer_delete(timer) == 0);
    sample_write(argv[4]);
    printf("%dx%d %08"PRIx32" %d pictures %d samples\n",ctx->width,ctx->height,check,repetitions,filled);
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
