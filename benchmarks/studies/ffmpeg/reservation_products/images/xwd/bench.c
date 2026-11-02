/* Time resident registered calls. Input setup and first invocation live outside the clock. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
static uint64_t now(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **arg) {
    if(argc!=7)return 2;
    int enc=!strcmp(arg[1],"encode"), w=atoi(arg[4]), h=atoi(arg[5]), n=atoi(arg[6]);
    enum AVPixelFormat fmt=av_get_pix_fmt(arg[3]);
    FILE *in=fopen(arg[2],"rb");if(!in||fseek(in,0,SEEK_END))return 3;
    long size=ftell(in);rewind(in);
    const AVCodec *codec=enc?avcodec_find_encoder(AV_CODEC_ID_XWD):avcodec_find_decoder(AV_CODEC_ID_XWD);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc();AVPacket *p=av_packet_alloc();
    ctx->thread_count=1;
    if(enc){ctx->width=w;ctx->height=h;ctx->pix_fmt=fmt;ctx->time_base=(AVRational){1,25};}
    if(avcodec_open2(ctx,codec,NULL)<0)return 4;
    if(enc) {
        f->width=w;f->height=h;f->format=fmt;if(av_frame_get_buffer(f,32)<0)return 5;
        int active=av_image_get_linesize(fmt,w,0);
        for(int y=0;y<h;y++)if(fread(f->data[0]+y*f->linesize[0],1,active,in)!=(size_t)active)return 6;
        if(fmt==AV_PIX_FMT_PAL8&&fread(f->data[1],1,1024,in)!=1024)return 7;
    } else if(av_new_packet(p,size)<0||fread(p->data,1,size,in)!=(size_t)size)return 8;
    fclose(in);uint64_t bytes=0,guard=0,start=0;
    for(int i=0;i<=n;i++){
        if(i==1)start=now();
        if(enc){
            f->pts=i;if(avcodec_send_frame(ctx,f)<0||avcodec_receive_packet(ctx,p)<0)return 9;
            if(i){bytes+=p->size;guard+=p->data[p->size-1];}av_packet_unref(p);
        } else {
            if(avcodec_send_packet(ctx,p)<0||avcodec_receive_frame(ctx,f)<0)return 10;
            if(i){bytes+=av_image_get_buffer_size(f->format,w,h,1);guard+=f->data[0][0]+f->data[0][av_image_get_linesize(f->format,w,0)-1];}
            av_frame_unref(f);
        }
    }
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %d\n",now()-start,bytes,guard,n);
    av_frame_free(&f);av_packet_free(&p);avcodec_free_context(&ctx);return 0;
}
