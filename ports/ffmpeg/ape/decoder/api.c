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

typedef struct { uint8_t *base; size_t size; int packet; } Mapping;
static int phase,filters,filter_frees,plane_allocs,plane_frees,pkt_allocs,pkt_frees,requests,scratch[2],step;
static void *filter[3];
static const char *fault;
static int is(const char *s) { return !strcmp(fault,s); }
static void drop(void *opaque,uint8_t *data)
{
    Mapping *m=opaque;if(m->packet)pkt_frees++;else plane_frees++;munmap(m->base,m->size);av_free(m);
}
static AVBufferRef *guard(size_t n,int packet)
{
    size_t page=sysconf(_SC_PAGESIZE),pages=(n+page-1)/page,total=(pages+1)*page;
    uint8_t *base=mmap(NULL,total,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(base==MAP_FAILED || mprotect(base+pages*page,page,PROT_NONE)<0)return NULL;
    Mapping *m=av_malloc(sizeof(*m));if(!m){munmap(base,total);return NULL;}
    *m=(Mapping){base,total,packet};AVBufferRef *ref=av_buffer_create(base+pages*page-n,n,drop,m,0);
    if(!ref){munmap(base,total);av_free(m);}return ref;
}
void *ape_test_malloc(size_t n)
{
    int track=phase==1 && (n==2240||n==2816||n==2432||n==5120||n==17408);
    char label[32];snprintf(label,sizeof(label),"filter%d",filters);
    int refuse=track&&is(label);if(refuse)av_max_alloc(1);void *p=av_malloc(n);if(refuse)av_max_alloc(INT_MAX);
    if(track){fprintf(stderr,"FILTER %d %zu %d\n",filters,n,!!p);if(p)filter[filters++]=p;}return p;
}
void ape_test_freep(void *slot)
{
    void *p;memcpy(&p,slot,sizeof(p));if(p)for(int i=0;i<filters;i++)if(filter[i]==p){filter[i]=NULL;filter_frees++;break;}
    av_freep(slot);
}
void ape_test_fast_padded_malloc(void *p,unsigned *cap,size_t n)
{
    int fail=phase==2 && step==0 && is("packet_alloc");if(fail)av_max_alloc(1);av_fast_padded_malloc(p,cap,n);if(fail)av_max_alloc(INT_MAX);
    if(phase==2){void *v;memcpy(&v,p,sizeof(v));fprintf(stderr,"PACKETBUF %zu %d\n",n,!!v);}
}
void ape_test_fast_malloc(void *p,unsigned *cap,size_t n)
{
    int fail=0;if(phase==2 && n>=8 && n%64==0){int ordinal=scratch[0]++;fail=step==0 && ((ordinal==0&&is("decoded_alloc")) || (ordinal==1&&is("interim_alloc")));}
    if(fail)av_max_alloc(1);av_fast_malloc(p,cap,n);if(fail)av_max_alloc(INT_MAX);
    if(fail){void *v;memcpy(&v,p,sizeof(v));fprintf(stderr,"REALFAIL %zu %d\n",n,!!v);}
}
static int get_frame(AVCodecContext *av,AVFrame *f,int flags)
{
    int ordinal=++requests,ch=f->ch_layout.nb_channels;size_t bytes=(size_t)f->nb_samples*av_get_bytes_per_sample(f->format);
    if(ordinal==1&&is("framebefore"))return AVERROR(ENOMEM);
    f->linesize[0]=bytes;
    for(int i=0;i<ch;i++){
        size_t extent=bytes-(ordinal==1&&i+1==ch&&is("physical"));AVBufferRef *r=guard(extent,0);if(!r)return AVERROR(ENOMEM);
        f->buf[i]=r;f->data[i]=r->data;memset(r->data,0xc5,extent);plane_allocs++;
        if(ordinal==1&&i==0&&is("frameafter"))return AVERROR(ENOMEM);
    }
    f->extended_data=f->data;return 0;
}
static void record(const uint8_t *p,size_t n) {uint8_t head[4];AV_WB32(head,n);fwrite(head,1,4,stdout);fwrite(p,1,n,stdout);}
static void emit(AVFrame *f)
{
    int ch=f->ch_layout.nb_channels,w=av_get_bytes_per_sample(f->format);size_t n=(size_t)f->nb_samples*ch*w;uint8_t *v=av_malloc(n);if(!v)abort();
    for(int i=0;i<f->nb_samples;i++)for(int j=0;j<ch;j++)memcpy(v+((size_t)i*ch+j)*w,f->extended_data[j]+i*w,w);
    record(v,n);av_free(v);
}
static void report(AVFrame *f,int rc,int got) {fprintf(stderr,"CALL %d %d %d %d %d %d\n",step,rc,got,f->nb_samples,!!f->buf[0],requests);}
static void keep(AVFrame *f,AVFrame *held){emit(f);if(!held->buf[0]&&av_frame_ref(held,f)<0)abort();}
static void receive(AVCodecContext *av,AVFrame *f,AVFrame *held)
{
    for(int i=0;i<2048;i++){int rc=avcodec_receive_frame(av,f);report(f,rc,rc==0);if(rc<0){av_frame_unref(f);return;}keep(f,held);av_frame_unref(f);}abort();
}
int main(int argc,char **argv)
{
    if(argc!=7)return 2;int direct=!strcmp(argv[1],"direct"),ch=atoi(argv[2]),depth=atoi(argv[3]);fault=argv[5];
    const AVCodec *codec=avcodec_find_decoder_by_name("ape");AVCodecContext *av=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc(),*held=av_frame_alloc();AVPacket *p=av_packet_alloc(),*saved=av_packet_alloc();
    if(!codec||!av||!f||!held||!p||!saved)return 2;
    av_log_set_level(AV_LOG_WARNING);av->thread_count=1;av->bits_per_coded_sample=depth;av->sample_rate=44100;av->get_buffer2=get_frame;av->err_recognition=atoi(argv[6]);if(ch)av_channel_layout_default(&av->ch_layout,ch);
    if(av_opt_set_int(av->priv_data,"max_samples",strtoll(argv[4],NULL,10),0)<0)return 2;
    uint8_t word[4];if(fread(word,1,4,stdin)!=4)return 2;unsigned extra=AV_RB32(word);
    if(extra){av->extradata=av_mallocz(extra+AV_INPUT_BUFFER_PADDING_SIZE);if(!av->extradata||fread(av->extradata,1,extra,stdin)!=extra)return 2;av->extradata_size=extra;}
    phase=1;int rc=avcodec_open2(av,codec,NULL);phase=0;fprintf(stderr,"OPEN %d %d %d %d\n",rc,av->sample_fmt,av->bits_per_raw_sample,av->ch_layout.nb_channels);if(rc<0)goto close;
    for(step=0;fread(word,1,4,stdin)==4;step++){
        size_t n=AV_RB32(word);uint8_t *input=av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);if(!input||fread(input,1,n,stdin)!=n)return 2;
        size_t physical=(step==0&&is("packetphysical"))?3:n+AV_INPUT_BUFFER_PADDING_SIZE;
        p->buf=guard(physical,1);if(!p->buf)return 2;pkt_allocs++;p->data=p->buf->data;p->size=n;memset(p->data,0,physical);memcpy(p->data,input,FFMIN(n,physical));av_free(input);
        if(!saved->buf&&!is("packetphysical")&&av_packet_ref(saved,p)<0)return 2;
        if(step&&is("flush"))avcodec_flush_buffers(av);phase=2;
        if(direct){for(int i=0;i<2048;i++){int got=0;rc=ffcodec(codec)->cb.decode(av,f,&got,p);report(f,rc,got);if(got)keep(f,held);av_frame_unref(f);if(rc!=0||!got)break;}}
        else {rc=avcodec_send_packet(av,p);fprintf(stderr,"SEND %d %d\n",step,rc);if(rc>=0)receive(av,f,held);}
        phase=0;av_packet_unref(p);
    }
    if(!direct){rc=avcodec_send_packet(av,NULL);fprintf(stderr,"DRAIN %d\n",rc);if(rc>=0)receive(av,f,held);}
close: avcodec_free_context(&av);fprintf(stderr,"CLOSE %d %d %d %d %d %d\n",pkt_allocs,pkt_frees,plane_allocs,plane_frees,filters,filter_frees);
    if(held->buf[0])emit(held);if(saved->buf)record(saved->data,saved->size);av_frame_free(&held);av_frame_free(&f);av_packet_free(&saved);av_packet_free(&p);
    fprintf(stderr,"RELEASE %d %d %d %d %d %d\n",pkt_allocs,pkt_frees,plane_allocs,plane_frees,filters,filter_frees);
    return pkt_allocs!=pkt_frees||plane_allocs!=plane_frees||filters!=filter_frees;
}
