/* Decode retained real packets; count only FFCodec send/receive, comparing every active row afterward. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"

static uint64_t stamp(clockid_t clock)
{
    struct timespec t;
    if (clock_gettime(clock, &t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static void pixels(const AVFrame *frame, const uint8_t *gold)
{
    const size_t row=2*(size_t)frame->width;
    for (int y=0; y<frame->height; y++)
        if (memcmp(frame->data[0]+(ptrdiff_t)y*frame->linesize[0],gold+y*row,row))
            abort();
}

int main(int argc, char **argv)
{
    if (argc!=7)
        return 2;
    const unsigned repetitions=atoi(argv[3]);
    const int intra=!strcmp(argv[2],"ifr2"), guest=!strcmp(argv[5],"guest");
    const int bad_index=atoi(argv[6]);
    AVFormatContext *format=NULL;
    const AVCodec *codec=NULL;
    if (!repetitions || avformat_open_input(&format,argv[1],NULL,NULL)<0 || avformat_find_stream_info(format,NULL)<0)
        return 3;
    int video=av_find_best_stream(format,AVMEDIA_TYPE_VIDEO,-1,-1,&codec,0);
    if (video<0 || strcmp(codec->name,"4xm"))
        return 4;
    AVCodecParameters *par=avcodec_parameters_alloc();
    if (!par || avcodec_parameters_copy(par,format->streams[video]->codecpar)<0)
        return 5;
    AVPacket *pkt=av_packet_alloc(), **input=NULL;
    unsigned int count=0;
    while (av_read_frame(format,pkt)>=0) {
        if (pkt->stream_index==video && (!intra || (pkt->size>=4 && !memcmp(pkt->data,"ifr2",4)))) {
            input=av_realloc_array(input,count+1,sizeof(*input));
            if (!input || !(input[count++]=av_packet_clone(pkt)))
                return 6;
        }
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    avformat_close_input(&format);
    if (!count || (intra && count!=5))
        return 7;
    FILE *f=fopen(argv[4],"rb");
    if (!f || fseek(f,0,SEEK_END))
        return 8;
    const size_t bytes=ftell(f), frame_bytes=2*(size_t)par->width*par->height;
    rewind(f);
    uint8_t *gold=av_malloc(bytes);
    if (!gold || bytes%frame_bytes || fread(gold,1,bytes,f)!=bytes)
        return 9;
    fclose(f);
    uint64_t cpu=0,wall=0;
    unsigned total=0, failed_packets=0;
    for (unsigned repetition=0; repetition<repetitions; repetition++) {
        AVCodecContext *ctx=avcodec_alloc_context3(codec);
        AVFrame *frame=av_frame_alloc(), *first=NULL, *last=NULL;
        if (!ctx || !frame || avcodec_parameters_to_context(ctx,par)<0)
            return 10;
        ctx->thread_count=1;
        if (avcodec_open2(ctx,codec,NULL)<0)
            return 11;
        unsigned got=0;
        for (unsigned i=0;i<count;i++) {
            uint64_t c=stamp(CLOCK_THREAD_CPUTIME_ID),w=stamp(CLOCK_MONOTONIC_RAW);
            if (guest) CALLGRIND_TOGGLE_COLLECT;
            int send=avcodec_send_packet(ctx,input[i]);
            int ret=avcodec_receive_frame(ctx,frame);
            if (guest) CALLGRIND_TOGGLE_COLLECT;
            wall+=stamp(CLOCK_MONOTONIC_RAW)-w;
            cpu+=stamp(CLOCK_THREAD_CPUTIME_ID)-c;
            if ((int)i==bad_index) {
                if (send!=AVERROR_INVALIDDATA || ret!=AVERROR(EAGAIN)) return 12;
                failed_packets++;
            } else if (send<0 || (ret<0 && ret!=AVERROR(EAGAIN))) return 12;
            if (!ret) {
                if ((got+1)*(uint64_t)frame_bytes>bytes)
                    return 13;
                pixels(frame,gold+got*frame_bytes);
                if (!got && !(first=av_frame_clone(frame)))
                    return 14;
                av_frame_free(&last);
                last=av_frame_clone(frame);
                if (!last) return 15;
                got++;
                av_frame_unref(frame);
            }
        }
        av_frame_free(&frame);
        avcodec_free_context(&ctx);
        if (got*frame_bytes!=bytes)
            return 16;
        pixels(first,gold); pixels(last,gold+bytes-frame_bytes);
        av_frame_free(&first); av_frame_free(&last);
        total+=got;
    }
    if (failed_packets!=repetitions*(bad_index>=0)) return 17;
    printf("packets %u frames %u pixel_bytes %zu cpu_ns %"PRIu64" wall_ns %"PRIu64" rejected %u\n",
           repetitions*count,total,repetitions*bytes,cpu,wall,failed_packets);
    for (unsigned i=0;i<count;i++) av_packet_free(&input[i]);
    av_free(input); av_free(gold); avcodec_parameters_free(&par);
    return 0;
}
