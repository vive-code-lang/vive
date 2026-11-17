/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/crc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void frames(AVCodecContext *ctx, AVFrame *f)
{
    const AVCRC *table=av_crc_get_table(AV_CRC_32_IEEE_LE);
    int ret;
    while((ret=avcodec_receive_frame(ctx,f))==0) {
        printf("frame %d %d %d %d %"PRId64" %"PRId64,f->width,f->height,f->pict_type,
               !!(f->flags&AV_FRAME_FLAG_KEY),f->pts,f->duration);
        for(int c=0;c<3;c++) {
            unsigned sum=0;
            int h=c?(f->height+1)/2:f->height, w=c?(f->width+1)/2:f->width;
            for(int y=0;y<h;y++) sum=av_crc(table,sum,f->data[c]+(ptrdiff_t)y*f->linesize[c],w);
            printf(" %08x",sum);
        }
        putchar('\n');av_frame_unref(f);
    }
    printf("receive %d\n",ret);
}

static uint8_t *sequence(AVCodecContext *c)
{
    for(int i=0;i+8<c->extradata_size;i++)
        if(!memcmp(c->extradata+i,"SEQH",4))return c->extradata+i;
    return NULL;
}

static void change_extra(AVCodecContext *c,const char *mode)
{
    if(!strcmp(mode,"no-extradata")) {
        av_freep(&c->extradata);c->extradata_size=0;return;
    }
    uint8_t *p=sequence(c);
    if(!p)return;
    int remaining=c->extradata_size-(p-c->extradata)-8;
    if(!strcmp(mode,"hide-seqh"))p[0]='X';
    else if(!strcmp(mode,"large-seqh"))AV_WB32(p+4,~0U);
    else if(!strcmp(mode,"empty-seqh"))AV_WB32(p+4,0);
    else if(!strcmp(mode,"custom-size")) {
        if(remaining>=4){p[8]=0xe0;p[9]=p[10]=p[11]=0;}
    } else if(!strcmp(mode,"short-watermark")) {
        AV_WB32(p+4,FFMIN(remaining,3));
    } else if(!strcmp(mode,"bad-zlib") && remaining>=12) {
        p[8+remaining/2]^=0xea;p[8+remaining-1]^=0x51;
    }
}

static void change_packet(AVPacket *pkt,const char *mode)
{
    if(av_packet_make_writable(pkt)<0 || pkt->size<8)return;
    if(!strcmp(mode,"bad-tag"))pkt->data[0]=0xe0;
    else if(!strcmp(mode,"short-prefix"))av_shrink_packet(pkt,1);
    else if(!strcmp(mode,"long-slice")){pkt->data[0]=0x61;memset(pkt->data+1,255,3);}
    else if(!strcmp(mode,"short-body"))av_shrink_packet(pkt,FFMAX(3,pkt->size/3));
    else if(!strcmp(mode,"bad-kind")) {
        pkt->data[0]=0x21;pkt->data[1]=5;memset(pkt->data+2,0,5);
    } else if(!strcmp(mode,"media-key")) {
        pkt->data[0]=0x21;pkt->data[1]=5;pkt->data[2]=0xc0;
    } else if(!strcmp(mode,"short-stop")) {
        pkt->data[0]=0x21;pkt->data[1]=1;pkt->data[2]=0x80;
    } else if(!strcmp(mode,"partial-copy")) {
        pkt->data[0]=0x61;pkt->data[1]=0;pkt->data[2]=0;pkt->data[3]=1;
    }
}

int main(int argc,char **argv)
{
    AVFormatContext *fmt=NULL;
    AVCodecContext *ctx=NULL;
    AVFrame *f=av_frame_alloc();
    AVPacket *p=av_packet_alloc();
    if(argc==2 && !strcmp(argv[1],"watermark-setup")) {
        static const uint8_t seq[]={ 'S','E','Q','H',0,0,0,2,0x18,0x08 };
        ctx=avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_SVQ3));
        ctx->width=160;ctx->height=120;
        ctx->extradata=av_mallocz(sizeof(seq)+AV_INPUT_BUFFER_PADDING_SIZE);
        if(!ctx->extradata)return 1;
        memcpy(ctx->extradata,seq,sizeof(seq));ctx->extradata_size=sizeof(seq);
        av_log_set_level(AV_LOG_QUIET);
        printf("open watermark %d\n",avcodec_open2(ctx,NULL,NULL));
        avcodec_free_context(&ctx);av_frame_free(&f);av_packet_free(&p);
        return 0;
    }
    if(argc!=4) return 1;
    const char *mode=argv[2];
    AVDictionary *opts=NULL;
    av_log_set_level(AV_LOG_QUIET);
    av_dict_set(&opts,"ignore_editlist","1",0);
    if(avformat_open_input(&fmt,argv[1],NULL,&opts)<0 || avformat_find_stream_info(fmt,NULL)<0)return 2;
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_SVQ3);
    int stream=av_find_best_stream(fmt,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);
    if(stream<0 || !codec) return 3;
    ctx=avcodec_alloc_context3(codec);
    if(avcodec_parameters_to_context(ctx,fmt->streams[stream]->codecpar)<0)return 4;
    ctx->thread_count=1;ctx->skip_frame=atoi(argv[3]);
    change_extra(ctx,mode);
    int ret=avcodec_open2(ctx,codec,NULL);
    printf("open %d %d %d has-b %d\n",ret,ctx->width,ctx->height,ctx->has_b_frames);
    if(ret>=0) {
        int i=0;
        while(i<32 && av_read_frame(fmt,p)>=0) {
            if(p->stream_index==stream) {
                if(!strcmp(mode,"flush") && i==6)avcodec_flush_buffers(ctx);
                if(i==3)change_packet(p,mode);
                if(strcmp(mode,"drop-key") || i) {
                    ret=avcodec_send_packet(ctx,p);
                    printf("send %d %d\n",i,ret);frames(ctx,f);
                }
                i++;
            }
            av_packet_unref(p);
        }
        ret=avcodec_send_packet(ctx,NULL);printf("drain %d\n",ret);frames(ctx,f);
    }
    av_frame_free(&f);av_packet_free(&p);avcodec_free_context(&ctx);
    avformat_close_input(&fmt);av_dict_free(&opts);return 0;
}
