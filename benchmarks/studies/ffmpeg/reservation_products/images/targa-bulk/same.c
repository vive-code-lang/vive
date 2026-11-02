/* Registered CPU time on a resident frame or packet, after initialization and one untimed call. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include "libavcodec/codec_internal.h"
extern const FFCodec ff_targa_trial_c,ff_targa_trial_old,ff_targa_trial_standard,ff_targa_trial_selected;
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "libavutil/log.h"
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return(uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int ac,char **av){
    if(ac!=9)return 2;
    int enc=!strcmp(av[1],"enc"),w=atoi(av[4]),h=atoi(av[5]),rle=atoi(av[6]),n=atoi(av[7]);
    enum AVPixelFormat fmt=av_get_pix_fmt(av[3]);av_log_set_level(AV_LOG_QUIET);
    FILE *in=fopen(av[2],"rb");if(!in)return 3;fseek(in,0,SEEK_END);long size=ftell(in);rewind(in);
    const AVCodec *codec=!strcmp(av[8],"old") ? &ff_targa_trial_old.p :
        !strcmp(av[8],"selected") ? &ff_targa_trial_selected.p :
        !strcmp(av[8],"standard") ? &ff_targa_trial_standard.p : &ff_targa_trial_c.p;
    AVCodecContext *ctx=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc();AVPacket *pkt=av_packet_alloc();
    ctx->thread_count=1;
    if(enc){ctx->width=w;ctx->height=h;ctx->pix_fmt=fmt;ctx->time_base=(AVRational){1,25};av_opt_set_int(ctx->priv_data,"rle",rle,0);}
    if(avcodec_open2(ctx,codec,NULL)<0)return 4;
    if(enc){
        f->width=w;f->height=h;f->format=fmt;
        if(av_frame_get_buffer(f,32)<0)return 5;
        int pitch=av_image_get_linesize(fmt,w,0);
        if((int64_t)pitch*h!=size)return 6;
        for(int y=0;y<h;y++)if(fread(f->data[0]+y*f->linesize[0],1,pitch,in)!=(size_t)pitch)return 7;
    }else{if(av_new_packet(pkt,size)<0||fread(pkt->data,1,size,in)!=(size_t)size)return 8;}
    fclose(in);uint64_t bytes=0,guard=0,start=0;
    for(int i=0;i<=n;i++){
        if(i==1)start=now();
        if(enc){
            f->pts=i;
            if(avcodec_send_frame(ctx,f)<0||avcodec_receive_packet(ctx,pkt)<0)return 9;
            if(i){bytes+=pkt->size;guard+=pkt->data[pkt->size-1];}
            av_packet_unref(pkt);
        }else{
            if(avcodec_send_packet(ctx,pkt)<0||avcodec_receive_frame(ctx,f)<0)return 10;
            if(i){bytes+=av_image_get_buffer_size(f->format,f->width,f->height,1);guard+=f->data[0][0]+f->data[0][f->width-1];}
            av_frame_unref(f);
        }
    }
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %d\n",now()-start,bytes,guard,n);
    av_frame_free(&f);av_packet_free(&pkt);avcodec_free_context(&ctx);return 0;
}
