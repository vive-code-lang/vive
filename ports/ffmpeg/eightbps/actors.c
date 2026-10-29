/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef EIGHTBPS_PROFILE
#include <valgrind/callgrind.h>
#define ACTIVE() CALLGRIND_TOGGLE_COLLECT
#else
#define ACTIVE() ((void)0)
#endif
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/intreadwrite.h"

static void num(int64_t n)
{
    uint8_t buf[8];
    AV_WL64(buf,n);
    fwrite(buf,1,sizeof(buf),stdout);
}

static int image(AVFrame *f)
{
    const int planes = f->format == AV_PIX_FMT_GBRAP ? 4 : f->format == AV_PIX_FMT_GBRP ? 3 : 1;
    num(f->format);num(f->width);num(f->height);num(f->pts);
    for(int p=0;p<planes;p++)
        for(int y=0;y<f->height;y++)
            fwrite(f->data[p]+(ptrdiff_t)y*f->linesize[p],1,f->width,stdout);
    if(f->format==AV_PIX_FMT_PAL8)fwrite(f->data[1],1,AVPALETTE_SIZE,stdout);
    return ferror(stdout);
}

static int movie(const char *path)
{
    AVFormatContext *input=NULL;AVCodecContext *ctx=NULL;const AVCodec *codec=NULL;
    AVFrame *f=av_frame_alloc(),*first=NULL,*last=NULL;AVPacket *pkt=av_packet_alloc(),*held=NULL;
    int stream,ret,count=0;
    if(!f||!pkt||avformat_open_input(&input,path,NULL,NULL)<0||avformat_find_stream_info(input,NULL)<0||
       (stream=av_find_best_stream(input,AVMEDIA_TYPE_VIDEO,-1,-1,&codec,0))<0)return 1;
    ctx=avcodec_alloc_context3(codec);
    if(!ctx||avcodec_parameters_to_context(ctx,input->streams[stream]->codecpar)<0||avcodec_open2(ctx,codec,NULL)<0)return 2;
    for(;;) {
        ret=av_read_frame(input,pkt);
        if(ret>=0&&pkt->stream_index!=stream){av_packet_unref(pkt);continue;}
        if(ret>=0){
            if(!held)held=av_packet_clone(pkt);
            num(0x706b74);num(pkt->pts);num(pkt->pos);num(pkt->size);fwrite(pkt->data,1,pkt->size,stdout);
        }
        int drain=ret<0;ACTIVE();int send=avcodec_send_packet(ctx,drain?NULL:pkt);ACTIVE();num(send);av_packet_unref(pkt);
        for(;;){
            ACTIVE();ret=avcodec_receive_frame(ctx,f);ACTIVE();if(ret<0)break;
            if(!first)first=av_frame_clone(f);
            av_frame_free(&last);last=av_frame_clone(f);
            num(0x6672616d);if(image(f))return 3;
            av_frame_unref(f);count++;
        }
        num(ret);
        if(drain||ret==AVERROR_EOF)break;
    }
    av_packet_free(&pkt);av_frame_free(&f);avcodec_free_context(&ctx);avformat_close_input(&input);
    if(!held||!first||!last)return 4;
    num(count);num(av_buffer_get_ref_count(held->buf));num(held->size);fwrite(held->data,1,held->size,stdout);
    num(av_buffer_get_ref_count(first->buf[0]));image(first);image(last);
    av_packet_free(&held);av_frame_free(&first);av_frame_free(&last);
    return ferror(stdout);
}

static int scenario, allocations;
static AVBufferRef *kept[AV_NUM_DATA_POINTERS];
static AVBufferRef *shared;

static void release_mapping(void *base,uint8_t *data)
{
    munmap(base,2*(size_t)sysconf(_SC_PAGESIZE));
}

static int buffer(AVCodecContext *ctx,AVFrame *f,int flags)
{
    allocations++;
    if(scenario==4)return AVERROR(ENOMEM);
    if(scenario==13){
        int ret=avcodec_default_get_buffer2(ctx,f,flags);if(ret<0)return ret;
        size_t size=sysconf(_SC_PAGESIZE);uint8_t *page=mmap(NULL,2*size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if(page==MAP_FAILED||mprotect(page+size,size,PROT_NONE))return AVERROR(ENOMEM);
        AVBufferRef *short_ref=av_buffer_create(page+size-3,3,release_mapping,page,0);
        if(!short_ref)return AVERROR(ENOMEM);
        int slot=1;while(slot<AV_NUM_DATA_POINTERS&&f->buf[slot])slot++;
        if(slot==AV_NUM_DATA_POINTERS)return AVERROR(ENOMEM);
        f->buf[slot]=f->buf[0];f->buf[0]=short_ref;f->data[0]=short_ref->data;
        memset(short_ref->data,0x5a,3);av_buffer_unref(&kept[0]);kept[0]=av_buffer_ref(short_ref);
        return kept[0]?0:AVERROR(ENOMEM);
    }
    if(scenario>=10){
        int planes=f->format==AV_PIX_FMT_GBRAP?4:f->format==AV_PIX_FMT_GBRP?3:1;
        int start=scenario==10?4096:scenario==11?0:planes*f->height*2+2;
        f->buf[0]=av_buffer_ref(shared);
        if(!f->buf[0])return AVERROR(ENOMEM);
        for(int p=0;p<planes;p++){
            f->data[p]=shared->data+start+p*512;
            f->linesize[p]=64;
        }
        if(scenario==12&&planes>1){
            f->data[2]=shared->data+start;
            f->data[0]=shared->data+start+1024;
        }
        if(f->format==AV_PIX_FMT_PAL8)f->data[1]=shared->data+start+2048;
        av_buffer_unref(&kept[0]);kept[0]=av_buffer_ref(shared);
        return kept[0]?0:AVERROR(ENOMEM);
    }
    int ret=avcodec_default_get_buffer2(ctx,f,flags);if(ret<0)return ret;
    for(int i=0;i<AV_NUM_DATA_POINTERS;i++)if(f->buf[i]){
        memset(f->buf[i]->data,0x5a,f->buf[i]->size);av_buffer_unref(&kept[i]);kept[i]=av_buffer_ref(f->buf[i]);
    }
    if(scenario==3){
        const int planes=f->format==AV_PIX_FMT_GBRAP?4:f->format==AV_PIX_FMT_GBRP?3:1;
        for(int i=0;i<planes;i++){
            f->data[i]+=(f->height-1)*f->linesize[i];
            f->linesize[i]=-f->linesize[i];
        }
    }
    if(scenario==9)f->buf[0]->size=3;
    return 0;
}

static int packet(AVPacket *p,int planes,int h,int width,int family)
{
    uint8_t wire[8192]={0};int rows=planes*h,at=2*rows;
    for(int i=0;i<rows;i++){
        int old=at;
        if(family==1){wire[at++]=width-1;for(int x=0;x<width;x++)wire[at++]=(uint8_t)(37*i+x+3);}
        else if(family==2){wire[at++]=128;wire[at++]=0xc0+i;}
        else {wire[at++]=(uint8_t)(257-width);wire[at++]=family==12&&i==0?0xff:0x13+11*i;}
        AV_WB16(wire+2*i,(family==5&&i==0)?1:at-old);
    }
    if(family==6)at=2*rows-1;
    if(family==7)at--;
    if(family==8){AV_WB16(wire,0);wire[at++]=0xe0;}
    if(family>=10&&family<=12){
        int pos=family==11?4096:0;
        av_buffer_unref(&shared);shared=av_buffer_allocz(8192);
        if(!shared||!(p->buf=av_buffer_ref(shared)))return 1;
        p->data=shared->data+pos;p->size=at;
    } else if(av_new_packet(p,at)<0)return 1;
    memcpy(p->data,wire,at);
    return 0;
}

static int synthetic(int which,int depth)
{
    int width=which==2?129:8,height=2,planes=depth==24?3:depth==32?4:1,ret;
    const AVCodec *decoder=avcodec_find_decoder(AV_CODEC_ID_8BPS);
    AVCodecContext *ctx=avcodec_alloc_context3(decoder);AVFrame *f=av_frame_alloc(),*hold=NULL;
    AVPacket *pkt=av_packet_alloc();scenario=which;allocations=0;
    ctx->bits_per_coded_sample=depth;ctx->width=width;ctx->height=height;ctx->get_buffer2=buffer;ctx->thread_count=1;
    ret=avcodec_open2(ctx,decoder,NULL);num(which);num(depth);num(ret);
    if(ret>=0)for(int n=0;n<2;n++){
        if(packet(pkt,planes,height,width,which))return 5;
        pkt->pts=700+n;
        if(depth==8&&n==0){uint8_t *pal=av_packet_new_side_data(pkt,AV_PKT_DATA_PALETTE,AVPALETTE_SIZE);if(!pal)return 6;for(int i=0;i<AVPALETTE_SIZE;i++)pal[i]=(uint8_t)(11*i+1);}
        ret=avcodec_send_packet(ctx,pkt);num(ret);av_packet_unref(pkt);
        ret=avcodec_receive_frame(ctx,f);num(ret);num(allocations);
        if(ret>=0){image(f);if(!hold)hold=av_frame_clone(f);av_frame_unref(f);}
    }
    av_frame_free(&f);avcodec_free_context(&ctx);av_packet_free(&pkt);
    av_buffer_unref(&shared);
    for(int i=0;i<AV_NUM_DATA_POINTERS;i++)if(kept[i]){
        num(i);num(av_buffer_get_ref_count(kept[i]));num(kept[i]->size);
        fwrite(kept[i]->data,1,kept[i]->size,stdout);av_buffer_unref(&kept[i]);
    }
    if(hold){num(0x68656c64);image(hold);av_frame_free(&hold);}
    return ferror(stdout);
}

int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_ERROR);
    if(argc==3&&atoi(argv[1])==13)setvbuf(stdout,NULL,_IONBF,0);
    if(argc==2)return movie(argv[1]);
    if(argc==3)return synthetic(atoi(argv[1]),atoi(argv[2]));
    return 2;
}
