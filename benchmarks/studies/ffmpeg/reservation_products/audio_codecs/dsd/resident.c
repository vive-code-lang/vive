#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sched.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/channel_layout.h"

static uint64_t now(clockid_t clock)
{
    struct timespec at;
    if (clock_gettime(clock,&at)) exit(11);
    return (uint64_t)at.tv_sec*1000000000+at.tv_nsec;
}

int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    AVFormatContext *media=NULL;
    if(avformat_open_input(&media,argv[1],NULL,NULL)<0 || avformat_find_stream_info(media,NULL)<0)return 3;
    int stream=av_find_best_stream(media,AVMEDIA_TYPE_AUDIO,-1,-1,NULL,0);
    if(stream<0)return 4;
    const AVCodecParameters *params=media->streams[stream]->codecpar;
    const AVCodec *codec=avcodec_find_decoder(params->codec_id);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVFrame *frame=av_frame_alloc(); AVPacket *pkt=av_packet_alloc();
    if(!codec||!ctx||!frame||!pkt || avcodec_parameters_to_context(ctx,params)<0)return 5;
    ctx->thread_count=1;
    if(avcodec_open2(ctx,codec,NULL)<0)return 6;
    uint64_t samples=0,packets=0,bytes=0,thread_ns=0,wall_ns=0;int cpu=sched_getcpu();
    int64_t first=0,last=0;
    while(av_read_frame(media,pkt)>=0) {
        if(pkt->stream_index==stream) {
            uint64_t start_wall=now(CLOCK_MONOTONIC_RAW),start_cpu=now(CLOCK_THREAD_CPUTIME_ID);
            int sent=avcodec_send_packet(ctx,pkt),rc=avcodec_receive_frame(ctx,frame);
            thread_ns+=now(CLOCK_THREAD_CPUTIME_ID)-start_cpu;
            wall_ns+=now(CLOCK_MONOTONIC_RAW)-start_wall;
            if(sent<0 || rc<0 || frame->nb_samples<=0 || frame->format!=AV_SAMPLE_FMT_FLTP)return 7;
            if(!packets)memcpy(&first,frame->extended_data[0],4);
            memcpy(&last,frame->extended_data[0]+4u*(frame->nb_samples-1),4);
            samples+=frame->nb_samples;packets++;bytes+=pkt->size;av_frame_unref(frame);
        }
        av_packet_unref(pkt);
    }
    if(avcodec_send_packet(ctx,NULL)<0 || avcodec_receive_frame(ctx,frame)!=AVERROR_EOF)return 8;
    printf("{\"codec\":\"%s\",\"workers\":%d,\"cpu\":%d,\"end_cpu\":%d,\"packets\":%"PRIu64",\"sample_frames\":%"PRIu64",\"coded_bytes\":%"PRIu64",\"thread_ns\":%"PRIu64",\"wall_ns\":%"PRIu64",\"first_word\":%"PRIi64",\"last_word\":%"PRIi64"}\n",codec->name,ctx->thread_count,cpu,sched_getcpu(),packets,samples,bytes,thread_ns,wall_ns,first,last);
    av_packet_free(&pkt);av_frame_free(&frame);avcodec_free_context(&ctx);avformat_close_input(&media);return 0;
}
