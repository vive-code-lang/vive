/* Rotate FFCodec implementations at four distinct addresses in one process.
   All four use the same libavcodec allocator, dispatcher, host ABI and input. */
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
struct FFCodec;
#define EXTERN(k) extern const struct FFCodec ff_xwd_encoder_##k, ff_xwd_decoder_##k
EXTERN(stock);EXTERN(fix);EXTERN(old);EXTERN(fast);
#define CODEC(dir,v) ((const AVCodec *)&ff_xwd_##dir##_##v)
static const AVCodec *encoders[]={CODEC(encoder,stock),CODEC(encoder,fix),CODEC(encoder,old),CODEC(encoder,fast)};
static const AVCodec *decoders[]={CODEC(decoder,stock),CODEC(decoder,fix),CODEC(decoder,old),CODEC(decoder,fast)};
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int argc,char **av){
    if(argc!=7)return 2;
    int enc=!strcmp(av[1],"encode"),w=atoi(av[4]),h=atoi(av[5]),n=atoi(av[6]);enum AVPixelFormat fmt=av_get_pix_fmt(av[3]);
    FILE *in=fopen(av[2],"rb");if(!in||fseek(in,0,SEEK_END))return 3;
    long size=ftell(in);rewind(in);AVFrame *source=av_frame_alloc();AVPacket *packet=av_packet_alloc();
    if(enc){
        source->width=w;source->height=h;source->format=fmt;if(av_frame_get_buffer(source,32)<0)return 4;
        int active=av_image_get_linesize(fmt,w,0);
        for(int y=0;y<h;y++)if(fread(source->data[0]+y*source->linesize[0],1,active,in)!=(size_t)active)return 5;
        if(fmt==AV_PIX_FMT_PAL8&&fread(source->data[1],1,1024,in)!=1024)return 6;
    }else if(av_new_packet(packet,size)<0||fread(packet->data,1,size,in)!=(size_t)size)return 7;
    fclose(in);AVCodecContext *ctx[4]={0};
    for(int i=0;i<4;i++){
        const AVCodec *c=(enc?encoders:decoders)[i];ctx[i]=avcodec_alloc_context3(c);
        ctx[i]->thread_count=1;if(enc){ctx[i]->width=w;ctx[i]->height=h;ctx[i]->pix_fmt=fmt;ctx[i]->time_base=(AVRational){1,25};}
        if(avcodec_open2(ctx[i],c,NULL)<0)return 8;
        printf("address %d %p\n",i,(const void*)c);
    }
    for(int group=-1;group<16;group++)for(int offset=0;offset<4;offset++){
        int a=(offset+group+1)%4,count=group<0?1:n;
        AVFrame *frame=av_frame_alloc();AVPacket *out=av_packet_alloc();uint64_t guard=0,start=now();
        for(int j=0;j<count;j++){
            if(enc){source->pts++;if(avcodec_send_frame(ctx[a],source)<0||avcodec_receive_packet(ctx[a],out)<0)return 9;
                guard+=out->size+(unsigned)out->data[0];av_packet_unref(out);}
            else{if(avcodec_send_packet(ctx[a],packet)<0||avcodec_receive_frame(ctx[a],frame)<0)return 10;
                guard+=frame->width+frame->data[0][0];av_frame_unref(frame);}
        }
        uint64_t elapsed=now()-start;
        printf("clock %d %d %"PRIu64" %"PRIu64"\n",group,a,elapsed,guard);
        av_packet_free(&out);av_frame_free(&frame);
    }
    for(int i=0;i<4;i++)avcodec_free_context(&ctx[i]);av_packet_free(&packet);av_frame_free(&source);return 0;
}
