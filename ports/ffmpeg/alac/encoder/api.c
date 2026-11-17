/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/encode.h"
#include "libavcodec/alac_data.h"
#include "libavcodec/internal.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

#define ALAC_COOKIE_SIZE (36+AV_INPUT_BUFFER_PADDING_SIZE)
static const char *fault;static int step,frame_count,frame_drop,output_count,output_drop,watch,window_new,window_drop,cookie_new,cookie_drop;
static size_t window_initial,window_current,analysis_current;static void *window_ptr,*cookie_ptr;
static int at(const char *s){return fault && !strcmp(fault,s);}
static void emit(const uint8_t *p,size_t n){uint8_t h[4];AV_WB32(h,n);fwrite(h,1,4,stdout);if(n)fwrite(p,1,n,stdout);}
void *__real_av_mallocz(size_t);
void __real_av_freep(void *);
int __real_ff_alloc_packet(AVCodecContext *,AVPacket *,int64_t);
#if defined(__APPLE__)
#define __real_av_mallocz av_mallocz
#define __real_av_freep av_freep
#define __real_ff_alloc_packet ff_alloc_packet
#endif
void *__wrap_av_mallocz(size_t bytes)
{
    int cookie=watch && bytes==ALAC_COOKIE_SIZE;
    int win=(watch && (bytes==window_initial || bytes==18448+4096*8))
         || (!watch && window_current && (bytes==window_current || bytes==analysis_current));
    if(!cookie && !win)return __real_av_mallocz(bytes);
    int fail=(cookie&&at("cookie")) || (win&&watch&&at("window")) || (win&&!watch&&step==1&&at("resize"));
    if(fail)av_max_alloc(1);void *data=__real_av_mallocz(bytes);if(fail)av_max_alloc(SIZE_MAX);
    if(data){if(cookie){cookie_new++;cookie_ptr=data;}else{window_new++;window_ptr=data;}}
    fprintf(stderr,"ALLOC %d %d %d\n",step,cookie?0:1,!!data);return data;
}
void __wrap_av_freep(void *ptr)
{
    void *p;memcpy(&p,ptr,sizeof(p));if(p && p==window_ptr){window_drop++;window_ptr=NULL;}if(p && p==cookie_ptr){cookie_drop++;cookie_ptr=NULL;}__real_av_freep(ptr);
}
typedef struct Guard {uint8_t *base;size_t extent;int output;} Guard;
static void drop_guard(void *opaque,uint8_t *p)
{
    Guard *g=opaque;munmap(g->base,g->extent);if(g->output)output_drop++;else frame_drop++;av_free(g);
}
static AVBufferRef *guarded(size_t length,int output)
{
    size_t page=sysconf(_SC_PAGESIZE),pages=(length+page-1)/page;if(!pages)pages=1;size_t n=(pages+1)*page;
    uint8_t *base=mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);if(base==MAP_FAILED||mprotect(base+pages*page,page,PROT_NONE))return NULL;
    Guard *g=av_malloc(sizeof(*g));if(!g)return NULL;*g=(Guard){base,n,output};AVBufferRef *ref=av_buffer_create(base+pages*page-length,length,drop_guard,g,0);
    if(!ref)return NULL;if(output)output_count++;else frame_count++;return ref;
}
int __wrap_ff_alloc_packet(AVCodecContext *c,AVPacket *pkt,int64_t size)
{
    int fail=step==0&&at("packet");if(fail)av_max_alloc(1);int rc=__real_ff_alloc_packet(c,pkt,size);if(fail)av_max_alloc(SIZE_MAX);
    if(rc>=0 && step==0 && at("packetphysical")){
        pkt->buf=guarded(3,1);if(!pkt->buf)return AVERROR(ENOMEM);pkt->data=pkt->buf->data;
    }
    fprintf(stderr,"PACKET %d %lld %d\n",step,(long long)size,rc);return rc;
}
static int user_output(AVCodecContext *c,AVPacket *pkt,int flags)
{
    if(step==0 && at("outputbefore"))return AVERROR(ENOMEM);
    pkt->buf=guarded(pkt->size+AV_INPUT_BUFFER_PADDING_SIZE,1);if(!pkt->buf)return AVERROR(ENOMEM);pkt->data=pkt->buf->data;
    return step==0 && at("outputafter")?AVERROR(ENOMEM):0;
}
static void environment(void)
{
    const char *mode=getenv("ALAC_FENV"),*cpu=getenv("ALAC_CPU");if(cpu){unsigned caps=0;if(av_parse_cpu_caps(&caps,cpu)<0)exit(2);av_force_cpu_flags(caps);}
    if(!mode)return;
    if(!strcmp(mode,"up"))fesetround(FE_UPWARD);else if(!strcmp(mode,"down"))fesetround(FE_DOWNWARD);else if(!strcmp(mode,"zero"))fesetround(FE_TOWARDZERO);
#if defined(__x86_64__)
    else if(!strcmp(mode,"ftz"))_mm_setcsr(_mm_getcsr()|0x8000);else if(!strcmp(mode,"daz"))_mm_setcsr(_mm_getcsr()|0x40);
#endif
}
int main(int argc,char **argv)
{
    if(argc!=9)return 2;int depth=atoi(argv[1]),channels=atoi(argv[2]),level=atoi(argv[3]),minimum=atoi(argv[4]),maximum=atoi(argv[5]),direct=!strcmp(argv[6],"direct");fault=argv[7];int requested=atoi(argv[8]);environment();
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_ALAC);AVCodecContext *c=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc(),*held_f=NULL;AVPacket *p=av_packet_alloc(),*held_p=av_packet_alloc();if(!c||!codec||!f||!p||!held_p)return 2;
    c->sample_fmt=depth==16?AV_SAMPLE_FMT_S16P:AV_SAMPLE_FMT_S32P;c->sample_rate=48000;c->time_base=(AVRational){1,48000};c->compression_level=level;c->bits_per_raw_sample=requested;c->get_encode_buffer=user_output;c->thread_count=1;
    if(channels<1||channels>8)return 2;if(av_channel_layout_copy(&c->ch_layout,ff_alac_ch_layouts+channels-1)<0)return 2;
    if(av_opt_set_int(c->priv_data,"min_prediction_order",minimum,0)<0 || av_opt_set_int(c->priv_data,"max_prediction_order",maximum,0)<0)return 2;
    window_initial=(4096+2+FFALIGN(maximum,4))*8;watch=1;int rc=avcodec_open2(c,codec,NULL);watch=0;
    fprintf(stderr,"OPEN %d %d %d %d %d\n",rc,c->sample_fmt,c->bits_per_raw_sample,c->frame_size,c->extradata_size);
    if(rc<0)goto close;emit(c->extradata,c->extradata_size);
    for(step=0;;step++){
        uint8_t h[4];if(fread(h,1,4,stdin)!=4)break;uint32_t n=AV_RB32(h);int unit=av_get_bytes_per_sample(c->sample_fmt);size_t size=(size_t)n*unit;
        if(n==UINT32_MAX){int send=direct?0:avcodec_send_frame(c,NULL),rec=direct?0:avcodec_receive_packet(c,p);fprintf(stderr,"DRAIN %d %d\n",send,rec);continue;}
        f->format=c->sample_fmt;f->nb_samples=n;f->sample_rate=48000;f->pts=step*4096;f->extended_data=f->data;if(av_channel_layout_copy(&f->ch_layout,&c->ch_layout)<0)return 2;
        for(int ch=0;ch<channels;ch++){
            size_t length=size;if(step==0 && ch==channels-1 && at("physical"))length--;
            f->buf[ch]=guarded(length,0);if(!f->buf[ch])return 2;f->data[ch]=f->buf[ch]->data;if(fread(f->data[ch],1,length,stdin)!=length)return 2;
            if(length<size && fgetc(stdin)==EOF)return 2;
        }
        f->linesize[0]=size;if(!held_f && !at("physical")){held_f=av_frame_clone(f);if(!held_f)return 2;}
        window_current=(n+2+FFALIGN(maximum,4))*8;analysis_current=18448+(size_t)n*8;int got=0,rec=0;
        rc=direct?ffcodec(codec)->cb.encode(c,p,f,&got):avcodec_send_frame(c,f);av_frame_unref(f);
        if(!direct){rec=avcodec_receive_packet(c,p);got=rec>=0;}
        if(got){emit(p->data,p->size);if(!held_p->data && av_packet_ref(held_p,p)<0)return 2;}
        fprintf(stderr,"CALL %d %d %d %d %d %d %d %d %d %d\n",step,rc,rec,got,p->size,!!p->buf,frame_count,frame_drop,output_count,output_drop);av_packet_unref(p);
    }
close:
    avcodec_free_context(&c);fprintf(stderr,"CLOSE %d %d %d %d %d %d %d %d\n",frame_count,frame_drop,output_count,output_drop,cookie_new,cookie_drop,window_new,window_drop);
    if(held_p->data)emit(held_p->data,held_p->size);if(held_f)emit(held_f->extended_data[0],held_f->buf[0]->size);
    av_packet_free(&held_p);av_packet_free(&p);av_frame_free(&held_f);av_frame_free(&f);
    fprintf(stderr,"RELEASE %d %d %d %d %d %d %d %d\n",frame_count,frame_drop,output_count,output_drop,cookie_new,cookie_drop,window_new,window_drop);
    return frame_count!=frame_drop || output_count!=output_drop || cookie_new!=cookie_drop || window_new!=window_drop;
}
