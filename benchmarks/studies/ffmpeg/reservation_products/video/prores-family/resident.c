#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/cpu.h"
static uint64_t ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static unsigned word(FILE *f){uint8_t b[4];if(fread(b,1,4,f)!=4)exit(2);return AV_RL32(b);}
int main(int argc,char **argv){
    if(argc!=3)return 2;FILE *in=fopen(argv[1],"rb");if(!in)return 3;
    unsigned tag=word(in),n=word(in),loops=atoi(argv[2]);AVPacket **packets=av_calloc(n,sizeof(*packets));
    for(unsigned i=0;i<n;i++){unsigned size=word(in),flags=word(in);if(flags)return 4;
        AVPacket *p=packets[i]=av_packet_alloc();if(av_new_packet(p,size)<0 || fread(p->data,1,size,in)!=size)return 5;}
    fclose(in);if(getenv("PR_FORCE_PORTABLE"))av_force_cpu_flags(0);av_log_set_level(AV_LOG_QUIET);
    const AVCodec *dec=avcodec_find_decoder_by_name("prores");AVCodecContext *c=avcodec_alloc_context3(dec);
    c->codec_tag=tag;c->thread_count=1;c->thread_type=0;AVFrame *frame=av_frame_alloc();
    if(avcodec_open2(c,dec,NULL)<0)return 6;
    uint64_t total=0,sum=0,frames=0,start=ns();
    for(unsigned j=0;j<loops;j++)for(unsigned i=0;i<n;i++){
        AVPacket *pkt=packets[i];if(avcodec_send_packet(c,pkt)<0)return 7;
        int code=0;while((code=avcodec_receive_frame(c,frame))>=0){
            sum+=AV_RN16(frame->data[0])+(uint64_t)AV_RN16(frame->data[0]+(frame->height-1)*frame->linesize[0]+2*(frame->width-1))+frame->width+frame->height+frame->flags+frame->format;
            av_frame_unref(frame);frames++;
        }
        if(code!=AVERROR(EAGAIN))return 8;total+=pkt->size;
    }
    uint64_t elapsed=ns()-start;
    av_frame_free(&frame);avcodec_free_context(&c);for(unsigned i=0;i<n;i++)av_packet_free(packets+i);av_free(packets);
    if(frames!=n*loops)return 9;printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",elapsed,frames,total,sum);return 0;
}
