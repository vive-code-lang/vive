/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/adler32.h"
#include "libavutil/avassert.h"

static uint64_t nanoseconds(clockid_t clock)
{
    struct timespec now;
    av_assert0(clock_gettime(clock,&now)==0);
    return (uint64_t)now.tv_sec*1000000000+now.tv_nsec;
}

static AVPacket *load_image(const char *name)
{
    FILE *input=fopen(name,"rb");
    av_assert0(input && fseek(input,0,SEEK_END)==0);
    long size=ftell(input);
    rewind(input);
    AVPacket *pkt=av_packet_alloc();
    av_assert0(pkt && size>0 && size<INT_MAX && av_new_packet(pkt,(int)size)==0);
    av_assert0(fread(pkt->data,1,size,input)==(size_t)size && fclose(input)==0);
    return pkt;
}

static AVAdler picture(AVCodecContext *ctx,AVPacket *pkt,AVFrame *frame,int sample)
{
    av_assert0(avcodec_send_packet(ctx,pkt)==0 && avcodec_receive_frame(ctx,frame)==0);
    AVAdler check=0;
    if (sample) {
        av_assert0(frame->format==AV_PIX_FMT_ARGB && frame->flags & AV_FRAME_FLAG_LOSSLESS);
        for(int y=0;y<frame->height;y++)
            check=av_adler32_update(check,frame->data[0]+(ptrdiff_t)y*frame->linesize[0],4*frame->width);
    }
    av_frame_unref(frame);
    av_assert0(avcodec_receive_frame(ctx,frame)==AVERROR(EAGAIN));
    return check;
}

int main(int argc,char **argv)
{
    av_assert0(argc==3);
    const int n=atoi(argv[2]);
    const AVCodec *codec=avcodec_find_decoder_by_name("webp");
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVFrame *frame=av_frame_alloc();
    AVPacket *pkt=load_image(argv[1]);
    av_assert0(n>0 && codec && ctx && frame);
    ctx->thread_count=1;
    av_assert0(avcodec_open2(ctx,codec,NULL)==0);
    AVAdler check=picture(ctx,pkt,frame,1);
    for(int i=0;i<8;i++)
        picture(ctx,pkt,frame,0);
    uint64_t wall=nanoseconds(CLOCK_MONOTONIC_RAW), cpu=nanoseconds(CLOCK_PROCESS_CPUTIME_ID);
    for(int i=0;i<n;i++)
        picture(ctx,pkt,frame,0);
    cpu=nanoseconds(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    wall=nanoseconds(CLOCK_MONOTONIC_RAW)-wall;
    printf("%d %d %d %08"PRIx32" %"PRIu64" %"PRIu64"\n",ctx->width,ctx->height,n,check,wall,cpu);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
