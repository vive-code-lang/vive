/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/adler32.h"
#include "libavutil/avassert.h"

typedef struct Clip {
    AVCodecParameters *params;
    AVPacket **packets;
    size_t n;
} Clip;

static Clip read_clip(const char *path)
{
    Clip clip = {0};
    AVFormatContext *f = NULL;
    av_assert0(avformat_open_input(&f,path,av_find_input_format("ivf"),NULL) == 0);
    clip.params = avcodec_parameters_alloc();
    av_assert0(clip.params && avcodec_parameters_copy(clip.params,f->streams[0]->codecpar) == 0);
    for (;;) {
        AVPacket *pkt = av_packet_alloc();
        av_assert0(pkt);
        int ret = av_read_frame(f,pkt);
        if (ret < 0) {
            av_assert0(ret == AVERROR_EOF);
            av_packet_free(&pkt);
            break;
        }
        clip.packets = av_realloc_array(clip.packets,clip.n+1,sizeof(*clip.packets));
        av_assert0(clip.packets);
        clip.packets[clip.n++] = pkt;
    }
    avformat_close_input(&f);
    return clip;
}

static AVCodecContext *open_decoder(const char *name, const Clip *clip)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    av_assert0(codec);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    av_assert0(ctx && avcodec_parameters_to_context(ctx,clip->params) == 0);
    ctx->thread_count = 1;
    av_assert0(avcodec_open2(ctx,codec,NULL) == 0);
    return ctx;
}

static size_t decode(AVCodecContext *ctx, const Clip *clip, AVFrame *frame, AVAdler *sum)
{
    size_t count = 0;
    avcodec_flush_buffers(ctx);
    for (size_t i = 0; i <= clip->n; i++) {
        av_assert0(avcodec_send_packet(ctx,i == clip->n ? NULL : clip->packets[i]) == 0);
        int ret;
        while ((ret=avcodec_receive_frame(ctx,frame)) == 0) {
            if (sum) {
                for (int plane=0; plane<3; plane++) {
                    int w=plane ? (frame->width+1)/2 : frame->width;
                    int h=plane ? (frame->height+1)/2 : frame->height;
                    const uint8_t *p=frame->data[plane];
                    for (int y=0; y<h; y++,p+=frame->linesize[plane])
                        *sum=av_adler32_update(*sum,p,w);
                }
            }
            count++;
            av_frame_unref(frame);
        }
        av_assert0(ret == (i == clip->n ? AVERROR_EOF : AVERROR(EAGAIN)));
    }
    return count;
}

static uint64_t ns(clockid_t clock)
{
    struct timespec t;
    av_assert0(clock_gettime(clock,&t) == 0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

int main(int argc, char **argv)
{
    av_assert0(argc == 4);
    int reps=atoi(argv[2]), trials=atoi(argv[3]);
    Clip clip = read_clip(argv[1]);
    const char *names[2] = {"vp8","vp8_vive"};
    AVCodecContext *ctx[2] = { open_decoder(names[0],&clip), open_decoder(names[1],&clip) };
    AVFrame *frame = av_frame_alloc();
    AVAdler sums[2] = {1,1};
    size_t counts[2];
    for (int i=0; i<2; i++) counts[i] = decode(ctx[i],&clip,frame,&sums[i]);
    av_assert0(counts[0] && counts[0]==counts[1] && sums[0]==sums[1]);
    printf("parity %zu %zu %08"PRIx32"\n",clip.n,counts[0],sums[0]);
    for (int trial=0; trial<trials; trial++) {
        for (int side=0; side<2; side++) {
            int i=(trial+side)%2;
            size_t output=0;
            uint64_t wall=ns(CLOCK_MONOTONIC_RAW), cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
            for (int j=0; j<reps; j++)
                output+=decode(ctx[i],&clip,frame,NULL);
            cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;
            wall=ns(CLOCK_MONOTONIC_RAW)-wall;
            av_assert0(output==counts[0]*reps);
            printf("trial %d %s %zu %"PRIu64" %"PRIu64"\n",trial,names[i],output,wall,cpu);
            fflush(stdout);
        }
    }
    av_frame_free(&frame);
    avcodec_free_context(&ctx[0]);
    avcodec_free_context(&ctx[1]);
    for (size_t i=0; i<clip.n; i++) av_packet_free(&clip.packets[i]);
    av_free(clip.packets);
    avcodec_parameters_free(&clip.params);
    return 0;
}
