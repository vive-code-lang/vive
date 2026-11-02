#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavutil/buffer.h"
#include "libavutil/channel_layout.h"
#include "libavutil/frame.h"

struct Guard {
    uint8_t *base;
    size_t mapped;
    int *released;
};
static int packet_freed[3],frame_freed[3],step;
static void release(void *opaque,uint8_t *data)
{
    struct Guard *g=opaque;(void)data;munmap(g->base,g->mapped);++*g->released;free(g);
}
static AVBufferRef *guard(size_t payload,int padding,int *released)
{
    size_t page=sysconf(_SC_PAGESIZE),bytes=payload+padding,head=((bytes+page-1)/page)*page;
    struct Guard *g=malloc(sizeof(*g));g->mapped=head+page;g->base=mmap(NULL,g->mapped,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);g->released=released;
    if(g->base==MAP_FAILED || mprotect(g->base+head,page,PROT_NONE))exit(12);
    return av_buffer_create(g->base+head-bytes,bytes,release,g,0);
}
static int get_frame(AVCodecContext *ctx,AVFrame *f,int flags)
{
    size_t bytes=(size_t)f->nb_samples*f->ch_layout.nb_channels*sizeof(float);
    f->buf[0]=guard(bytes,0,&frame_freed[step]);if(!f->buf[0])return AVERROR(ENOMEM);
    f->data[0]=f->extended_data[0]=f->buf[0]->data;f->linesize[0]=bytes;memset(f->data[0],0x4b,bytes);return 0;
}
int main(int argc,char **argv)
{
    if(argc!=5)return 2;int omit=!strcmp(argv[1],"skip");FILE *source=fopen(argv[2],"rb"),*output=fopen(argv[3],"wb"),*saved=fopen(argv[4],"wb");
    const AVCodec *codec=avcodec_find_decoder_by_name("dst");AVCodecContext *ctx=avcodec_alloc_context3(codec);AVFrame *frame=av_frame_alloc(),*held=NULL;AVPacket *keep=av_packet_alloc();
    ctx->sample_rate=352800;ctx->thread_count=1;ctx->get_buffer2=get_frame;av_channel_layout_default(&ctx->ch_layout,2);
    if(!source||!output||!saved||avcodec_open2(ctx,codec,NULL)<0)return 3;
    for(step=0;step<3;step++) {
        uint8_t raw[9408];if(fread(raw,1,sizeof(raw),source)!=sizeof(raw))return 4;
        if(omit && step==1){puts("1 omitted");continue;}
        int size=9409-(step==1);AVPacket *pkt=av_packet_alloc();pkt->buf=guard(size,AV_INPUT_BUFFER_PADDING_SIZE,&packet_freed[step]);pkt->data=pkt->buf->data;pkt->size=size;pkt->data[0]=0;memcpy(pkt->data+1,raw,size-1);pkt->pts=step*4704;
        if(step==0 && av_packet_ref(keep,pkt)<0)return 5;
        int sent=avcodec_send_packet(ctx,pkt),rc=sent<0?sent:avcodec_receive_frame(ctx,frame);
        printf("%d sent=%d rc=%d\n",step,sent,rc);
        if(rc==0){if(frame->nb_samples!=4704 || fwrite(frame->data[0],8,4704,output)!=4704)return 6;if(!step && !(held=av_frame_clone(frame)))return 7;av_frame_unref(frame);}
        av_packet_free(&pkt);
    }
    avcodec_free_context(&ctx);if(!held||keep->size!=9409||packet_freed[0]||frame_freed[0])return 8;
    if(fwrite(keep->data,1,keep->size,saved)!=(size_t)keep->size || fwrite(held->data[0],8,4704,saved)!=4704)return 9;
    av_packet_free(&keep);av_frame_free(&held);av_frame_free(&frame);printf("released packet=%d,%d,%d frame=%d,%d,%d\n",packet_freed[0],packet_freed[1],packet_freed[2],frame_freed[0],frame_freed[1],frame_freed[2]);fclose(source);return fclose(output)||fclose(saved);
}
