/* Profile only avcodec_send and receive on the three frames of the original movie. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef RESIDENT_TIMING
#include <stdint.h>
#include <time.h>
static uint64_t cpu_start, wall_start, cpu_total, wall_total;
static uint64_t now(clockid_t clock)
{
    struct timespec ts;
    clock_gettime(clock,&ts);
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}
static void start_interval(int measure)
{
    if (measure) {
        cpu_start=now(CLOCK_THREAD_CPUTIME_ID);
        wall_start=now(CLOCK_MONOTONIC_RAW);
    }
}
static void stop_interval(int measure)
{
    if (measure) {
        wall_total+=now(CLOCK_MONOTONIC_RAW)-wall_start;
        cpu_total+=now(CLOCK_THREAD_CPUTIME_ID)-cpu_start;
    }
}
#else
#include <valgrind/callgrind.h>
#define start_interval(measure) CALLGRIND_TOGGLE_COLLECT
#define stop_interval(measure) CALLGRIND_TOGGLE_COLLECT
#endif
#include "libavcodec/avcodec.h"
#ifndef RGB10_WIDTH
#define RGB10_WIDTH 640
#define RGB10_HEIGHT 480
#endif
enum { W=RGB10_WIDTH, H=RGB10_HEIGHT, FRAMES=3 };
int main(int argc,char **argv)
{
    if (argc!=5) return 2;
    const int encoding=atoi(argv[1]), kind=atoi(argv[2]), loops=atoi(argv[4]);
    enum AVCodecID ids[]={AV_CODEC_ID_R210,AV_CODEC_ID_R10K,AV_CODEC_ID_AVRP};
    const AVCodec *codec=encoding?avcodec_find_encoder(ids[kind]):avcodec_find_decoder(ids[kind]);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->width=W;ctx->height=H;ctx->pix_fmt=AV_PIX_FMT_GBRP10;ctx->thread_count=1;
    ctx->time_base=(AVRational){1,25};
    if (avcodec_open2(ctx,codec,NULL)<0) return 3;
    FILE *input=fopen(argv[3],"rb");
    size_t pitch=kind==1 ? W : (W+63)&~63;
    size_t size=encoding ? W*H*6 : pitch*H*4;
    uint8_t *raw=malloc(FRAMES*size);
    if (!input || fread(raw,size,FRAMES,input)!=FRAMES) return 4;
    fclose(input);
    AVFrame *frame=av_frame_alloc();AVPacket *packet=av_packet_alloc();
    for (int t=0;t<FRAMES*loops;t++) {
        const uint8_t *src=raw+(t%FRAMES)*size;int sent,got;
        if (encoding) {
            frame->width=W;frame->height=H;frame->format=ctx->pix_fmt;frame->pts=t;
            if (av_frame_get_buffer(frame,32)<0) return 5;
            for (int c=0;c<3;c++)for (int y=0;y<H;y++)
                memcpy(frame->data[c]+y*frame->linesize[c],src+2*W*(c*H+y),2*W);
        } else {
            if (av_new_packet(packet,size)<0) return 6;
            memcpy(packet->data,src,size);packet->pts=t;
        }
        start_interval(t>=FRAMES);
        if (encoding) {
            sent=avcodec_send_frame(ctx,frame);
            got=avcodec_receive_packet(ctx,packet);
        } else {
            sent=avcodec_send_packet(ctx,packet);
            got=avcodec_receive_frame(ctx,frame);
        }
        stop_interval(t>=FRAMES);
        if (sent || got) return 7;
        if (t<FRAMES) {
            if (encoding) fwrite(packet->data,1,packet->size,stdout);
            else for (int c=0;c<3;c++)for (int y=0;y<H;y++)
                fwrite(frame->data[c]+y*frame->linesize[c],1,2*W,stdout);
        }
        av_packet_unref(packet);av_frame_unref(frame);
    }
    av_packet_free(&packet);av_frame_free(&frame);avcodec_free_context(&ctx);free(raw);
#ifdef RESIDENT_TIMING
    fprintf(stderr,"resident %d %llu %llu\n",FRAMES*(loops-1),
            (unsigned long long)cpu_total,(unsigned long long)wall_total);
#endif
    return ferror(stdout);
}
