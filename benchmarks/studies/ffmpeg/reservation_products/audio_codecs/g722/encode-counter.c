#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
int main(int argc,char **argv){
    if(argc!=5)return 2;
    int n=atoi(argv[1]),frames=atoi(argv[2]),depth=atoi(argv[3]);if(!atoi(argv[4]))av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    const AVCodec *codec=avcodec_find_encoder_by_name("g722");AVCodecContext *c=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc();AVPacket *p=av_packet_alloc();
    if(!codec||!c||!f||!p)return 2;
    c->sample_rate=16000;c->time_base=(AVRational){1,16000};c->sample_fmt=AV_SAMPLE_FMT_S16;c->trellis=depth;c->frame_size=n;
    av_channel_layout_default(&c->ch_layout,1);if(avcodec_open2(c,codec,NULL)<0)return 3;
    f->nb_samples=n;f->sample_rate=16000;f->format=c->sample_fmt;if(av_channel_layout_copy(&f->ch_layout,&c->ch_layout)<0||av_frame_get_buffer(f,0)<0)return 2;
    for(int i=0;i<frames;i++){
        if(fread(f->data[0],2,n,stdin)!=(size_t)n)return 2;
        for(int j=0;j<n;j++)((int16_t *)f->data[0])[j]=AV_RL16(f->data[0]+2*j);
        f->pts=(int64_t)i*n;
        CALLGRIND_TOGGLE_COLLECT;
        int send=avcodec_send_frame(c,f),receive=avcodec_receive_packet(c,p);
        CALLGRIND_TOGGLE_COLLECT;
        if(send<0||receive<0||p->size!=n/2)return 3;
        fwrite(p->data,1,p->size,stdout);av_packet_unref(p);
    }
    avcodec_free_context(&c);av_frame_free(&f);av_packet_free(&p);return 0;
}
