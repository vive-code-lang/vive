/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/buffer.h"
#include "libavutil/channel_layout.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint8_t *base; size_t length; } Mapping;
static void *storage[6];
static int tracking,active,allocs,frees,packets,packet_frees,planes,plane_frees,requests,step;
static size_t words;
static const char *fault;
static int is(const char *s){return fault && !strcmp(fault,s);}

void *alac_test_malloc(size_t n)
{
    if(!tracking || (n!=words && n!=words+AV_INPUT_BUFFER_PADDING_SIZE))
        return av_malloc(n);
    int ordinal=++active;
    char name[32];snprintf(name,sizeof(name),"slot%d",ordinal);
    if(is(name))av_max_alloc(1);
    void *ptr=av_malloc(n);
    if(is(name))av_max_alloc(INT_MAX);
    if(ptr){
        if(allocs>=6)abort();
        storage[allocs++]=ptr;
    }
    fprintf(stderr,"ALLOC %d %zu %d\n",ordinal,n,!!ptr);return ptr;
}
void alac_test_freep(void *slot)
{
    void *ptr;memcpy(&ptr,slot,sizeof(ptr));
    if(ptr)for(int j=0;j<allocs;j++)if(storage[j]==ptr){storage[j]=NULL;frees++;break;}
    av_freep(slot);
}
static void free_plane(void *opaque,uint8_t *data)
{
    Mapping *s=opaque;munmap(s->base,s->length);av_free(s);plane_frees++;
}
static void free_packet(void *opaque,uint8_t *data)
{
    if(opaque){Mapping *s=opaque;munmap(s->base,s->length);av_free(s);}
    else av_free(data);
    packet_frees++;
}

static int get_frame(AVCodecContext *c,AVFrame *f,int flags)
{
    int ordinal=++requests,ch=f->ch_layout.nb_channels;
    if(ordinal==1 && is("framebefore"))return AVERROR(ENOMEM);
    int n=f->nb_samples*av_get_bytes_per_sample(f->format);
    f->linesize[0]=(n+63)&~63;size_t page=sysconf(_SC_PAGESIZE);
    for(int j=0;j<ch;j++){
        size_t actual=ordinal==1 && is("physical") && j==ch-1 ? n-1 : f->linesize[0];
        size_t payload=(actual+page-1)/page*page,length=payload+page;
        uint8_t *base=mmap(NULL,length,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
        if(base==MAP_FAILED)return AVERROR(ENOMEM);
        if(mprotect(base+payload,page,PROT_NONE)<0){munmap(base,length);return AVERROR(ENOMEM);}
        Mapping *s=av_malloc(sizeof(*s));
        if(!s){munmap(base,length);return AVERROR(ENOMEM);}
        s->base=base;s->length=length;
        uint8_t *data=base+payload-actual;memset(data,0xa5,actual);
        f->buf[j]=av_buffer_create(data,actual,free_plane,s,0);
        if(!f->buf[j]){munmap(base,length);av_free(s);return AVERROR(ENOMEM);}
        f->data[j]=data;planes++;
        if(ordinal==1 && is("frameafter") && j==0)return AVERROR(ENOMEM);
    }
    f->extended_data=f->data;return 0;
}

static void emit(AVFrame *f)
{
    int width=av_get_bytes_per_sample(f->format),ch=f->ch_layout.nb_channels;
    uint8_t len[4];AV_WB32(len,f->nb_samples*ch*width);fwrite(len,1,4,stdout);
    for(int i=0;i<f->nb_samples;i++)for(int c=0;c<ch;c++)fwrite(f->extended_data[c]+i*width,1,width,stdout);
}
static int keep(AVFrame *f,AVFrame *held)
{
    emit(f);return held->buf[0]?0:av_frame_ref(held,f);
}
static void report(AVFrame *f,int rc,int got)
{
    fprintf(stderr,"CALL %d %d %d %d %d %d %d %d\n",step,rc,got,f->nb_samples,!!f->buf[0],requests,planes,plane_frees);
}
static int receive(AVCodecContext *ctx,AVFrame *f,AVFrame *held)
{
    for(int i=0;i<1024;i++){
        int rc=avcodec_receive_frame(ctx,f);report(f,rc,rc==0);
        if(rc<0){av_frame_unref(f);return rc;}
        if(keep(f,held)<0)return AVERROR(ENOMEM);
        av_frame_unref(f);
    }
    return AVERROR_BUG;
}

int main(int argc,char **argv)
{
    if(argc!=5)return 2;
    int direct=!strcmp(argv[1],"direct"),ch=atoi(argv[2]),bug=atoi(argv[3]);fault=argv[4];
    av_log_set_level(AV_LOG_WARNING);
    const AVCodec *codec=avcodec_find_decoder_by_name("alac");AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVFrame *frame=av_frame_alloc(),*held=av_frame_alloc();AVPacket *packet=av_packet_alloc(),*retained=av_packet_alloc();
    if(!codec || !ctx || !frame || !held || !packet || !retained)return 2;
    uint8_t length[4];
    if(fread(length,1,4,stdin)!=4)return 2;
    unsigned n=AV_RB32(length);
    if(n){
        ctx->extradata=av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);if(!ctx->extradata)return 2;
        if(fread(ctx->extradata,1,n,stdin)!=n)return 2;
        ctx->extradata_size=n;
    }
    if(n>=36)words=(size_t)AV_RB32(ctx->extradata+12)*4;
    ctx->thread_count=1;ctx->get_buffer2=get_frame;
    if(ch)av_channel_layout_default(&ctx->ch_layout,ch);
    if(av_opt_set_int(ctx->priv_data,"extra_bits_bug",bug,0)<0)return 2;
    tracking=n>=36 && words!=0;
    int rc=avcodec_open2(ctx,codec,NULL);tracking=0;
    fprintf(stderr,"OPEN %d %d %d %d %d %d %d\n",rc,ctx->sample_fmt,ctx->sample_rate,ctx->bits_per_raw_sample,
            ctx->ch_layout.nb_channels,allocs,frees);
    if(rc<0)goto close;
    for(step=0;fread(length,1,4,stdin)==4;step++){
        int size=AV_RB32(length);uint8_t *data=av_mallocz((size_t)size+AV_INPUT_BUFFER_PADDING_SIZE);
        if(!data || fread(data,1,size,stdin)!=(size_t)size)return 2;
        size_t physical=size+AV_INPUT_BUFFER_PADDING_SIZE;Mapping *map=NULL;
        if(is("packetphysical") && !step && size>=3){
            size_t page=sysconf(_SC_PAGESIZE);map=av_malloc(sizeof(*map));if(!map)return 2;
            map->length=2*page;map->base=mmap(NULL,map->length,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
            if(map->base==MAP_FAILED || mprotect(map->base+page,page,PROT_NONE)<0)return 2;
            physical=3;uint8_t *end=map->base+page-physical;memcpy(end,data,physical);av_free(data);data=end;
        }
        packet->buf=av_buffer_create(data,physical,free_packet,map,0);if(!packet->buf)return 2;
        packet->data=data;packet->size=size;packets++;
        if(!step && !is("packetphysical") && av_packet_ref(retained,packet)<0)return 2;
        if(step==1 && is("flush"))avcodec_flush_buffers(ctx);
        if(direct){
            int got=0;rc=ffcodec(codec)->cb.decode(ctx,frame,&got,packet);report(frame,rc,got);
            if(rc>=0 && got && keep(frame,held)<0)return 2;
            av_frame_unref(frame);
        }else{
            rc=avcodec_send_packet(ctx,packet);fprintf(stderr,"SEND %d %d\n",step,rc);
            if(rc>=0)receive(ctx,frame,held);
        }
        av_packet_unref(packet);
    }
    if(!direct){rc=avcodec_send_packet(ctx,NULL);fprintf(stderr,"DRAIN %d\n",rc);if(rc>=0)receive(ctx,frame,held);}
close:
    avcodec_free_context(&ctx);
    fprintf(stderr,"CLOSE %d %d %d %d %d %d\n",packets,packet_frees,planes,plane_frees,allocs,frees);
    if(held->buf[0])emit(held);
    if(retained->buf){uint8_t sz[4];AV_WB32(sz,retained->size);fwrite(sz,1,4,stdout);fwrite(retained->data,1,retained->size,stdout);}
    av_frame_free(&held);av_frame_free(&frame);av_packet_free(&retained);av_packet_free(&packet);
    fprintf(stderr,"RELEASE %d %d %d %d %d %d\n",packets,packet_frees,planes,plane_frees,allocs,frees);
    return packets!=packet_frees || planes!=plane_frees || allocs!=frees;
}
