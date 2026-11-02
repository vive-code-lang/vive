/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#define main decoder_bench_main
#include "../decoder_bench.c"
#undef main
#include "sample_pc.h"

int main(int argc, char **argv)
{
    av_assert0(argc == 6);
    const int repetitions = atoi(argv[3]), interval_us = atoi(argv[4]);
    Clip clip = read_clip(argv[2]);
    AVCodecContext *stock = open_decoder("vp8", &clip), *vive = open_decoder("vp8_vive", &clip);
    AVFrame *frame = av_frame_alloc();
    AVAdler a = 1, b = 1;
    size_t frames = decode(stock, &clip, frame, &a);
    av_assert0(frames == decode(vive, &clip, frame, &b) && a == b);
    AVCodecContext *ctx = !strcmp(argv[1],"vp8") ? stock : vive;
    timer_t timer = sample_begin(interval_us);
    size_t got = 0;
    for (int i = 0; i < repetitions; i++) got += decode(ctx, &clip, frame, NULL);
    av_assert0(timer_delete(timer) == 0 && got == repetitions*frames);
    sample_write(argv[5]);
    printf("%s %zu packet(s)/%zu visible %08"PRIx32" reps %d sampled %d\n",argv[1],clip.n,frames,a,repetitions,filled);
    avcodec_free_context(&stock);
    avcodec_free_context(&vive);
    av_frame_free(&frame);
    for(size_t i=0; i<clip.n; i++) av_packet_free(&clip.packets[i]);
    av_free(clip.packets);
    avcodec_parameters_free(&clip.params);
}
