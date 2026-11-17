/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/intreadwrite.h"

typedef struct {void *mapping;size_t bytes;} PlaneMap;
typedef struct {void *address;int live;} Storage;
static Storage owners[18];
static const char *failure;
static int track,step,growth,reallocs,allocations,releases,planes_new,planes_free,input_new,input_free,frames_requested;
static int match(const char *s){return failure && !strcmp(failure,s);}

static void update_slot(int i,void *ptr)
{
    if(!owners[i].live && ptr){allocations++;owners[i].live=1;}
    else if(owners[i].live && !ptr){releases++;owners[i].live=0;}
    owners[i].address=ptr;
}
void *av_fast_realloc(void *,unsigned *,size_t);
void *shorten_test_av_fast_realloc(void *old,unsigned *capacity,size_t requested)
{
    if(!track)return av_fast_realloc(old,capacity,requested);
    int ordinal=++growth;unsigned prior=*capacity;
    int fail=(ordinal==1 && match("stream")) || (ordinal==2 && match("growth"));
    if(fail)av_max_alloc(1);
    void *p=av_fast_realloc(old,capacity,requested);
    if(fail)av_max_alloc(INT_MAX);
    if(p)update_slot(0,p);
    fprintf(stderr,"GROW %d %zu %u %u %d\n",ordinal,requested,prior,*capacity,!!p);
    return p;
}
int av_reallocp_array(void *,size_t,size_t);
int shorten_test_av_reallocp_array(void *p,size_t n,size_t size)
{
    if(!track)return av_reallocp_array(p,n,size);
    int ordinal=++reallocs;void *before;memcpy(&before,p,sizeof(before));
    int slot=0;for(int i=1;i<18;i++)if(owners[i].live && owners[i].address==before){slot=i;break;}
    if(!slot){for(int i=1;i<18;i++)if(!owners[i].live){slot=i;break;}}
    char name[32];snprintf(name,sizeof(name),"slot%d",ordinal);
    int fail=match(name);
    if(fail)av_max_alloc(1);
    int rc=av_reallocp_array(p,n,size);
    if(fail)av_max_alloc(INT_MAX);
    void *after;memcpy(&after,p,sizeof(after));if(slot)update_slot(slot,after);
    fprintf(stderr,"ARRAY %d %zu %zu %d %d\n",ordinal,n,size,rc,!!after);
    return rc;
}
void av_freep(void *);
void shorten_test_av_freep(void *p)
{
    void *before;memcpy(&before,p,sizeof(before));
    if(track && before)for(int i=0;i<18;i++)if(owners[i].live && owners[i].address==before){update_slot(i,NULL);break;}
    av_freep(p);
}
static void free_plane(void *opaque,uint8_t *p)
{
    PlaneMap *m=opaque;munmap(m->mapping,m->bytes);av_free(m);planes_free++;
}
static void free_packet(void *opaque,uint8_t *p){av_free(p);input_free++;}
static int get_frame(AVCodecContext *c,AVFrame *f,int flags)
{
    int ordinal=++frames_requested;
    if(ordinal==1 && match("framebefore"))return AVERROR(ENOMEM);
    const int width=av_get_bytes_per_sample(f->format),ch=f->ch_layout.nb_channels;
    int n=f->nb_samples*width;
    f->linesize[0]=n;
    long page=sysconf(_SC_PAGESIZE);
    for(int i=0;i<ch;i++){
        int actual=ordinal==1 && match("physical") && i==ch-1?n-1:n;
        size_t payload=(actual+page-1)/page*page,mapping=payload+page;
        uint8_t *base=mmap(NULL,mapping,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
        if(base==MAP_FAILED || mprotect(base+payload,page,PROT_NONE)<0)return AVERROR(ENOMEM);
        PlaneMap *span=av_malloc(sizeof(*span));if(!span)return AVERROR(ENOMEM);
        span->mapping=base;span->bytes=mapping;
        uint8_t *data=base+payload-actual;memset(data,0xa5,actual);
        f->buf[i]=av_buffer_create(data,actual,free_plane,span,0);if(!f->buf[i])return AVERROR(ENOMEM);
        f->data[i]=data;planes_new++;
        if(ordinal==1 && match("frameafter") && i==0)return AVERROR(ENOMEM);
    }
    f->extended_data=f->data;return 0;
}
static void emit(AVFrame *f)
{
    uint8_t size[4];int ch=f->ch_layout.nb_channels,w=av_get_bytes_per_sample(f->format);
    AV_WB32(size,f->nb_samples*ch*w);fwrite(size,1,4,stdout);
    for(int i=0;i<f->nb_samples;i++)for(int c=0;c<ch;c++)fwrite(f->extended_data[c]+i*w,1,w,stdout);
}
static int remember(AVFrame *f,AVFrame *held)
{
    emit(f);return held->buf[0]?0:av_frame_ref(held,f);
}
static void report(AVCodecContext *c,AVFrame *f,int left,int rc,int got)
{
    fprintf(stderr,"CALL %d %d %d %d %d %d %d %d %d %d %d\n",step,left,rc,got,f->nb_samples,!!f->buf[0],
            c->ch_layout.nb_channels,c->sample_rate,c->bits_per_coded_sample,planes_new,planes_free);
}
static int receive(AVCodecContext *c,AVFrame *f,AVFrame *held,int limit)
{
    for(int i=0;i<limit;i++){
        int rc=avcodec_receive_frame(c,f);report(c,f,-1,rc,rc==0);
        if(rc<0){av_frame_unref(f);return rc;}
        if(remember(f,held)<0)return AVERROR(ENOMEM);
        av_frame_unref(f);
    }
    return AVERROR_BUG;
}
int main(int argc,char **argv)
{
    if(argc!=6)return 2;
    int direct=!strcmp(argv[1],"direct"),hz=atoi(argv[2]),ch=atoi(argv[3]),bits=atoi(argv[4]);failure=argv[5];
    av_log_set_level(AV_LOG_WARNING);
    const AVCodec *codec=avcodec_find_decoder_by_name("shorten");AVCodecContext *c=avcodec_alloc_context3(codec);
    AVPacket *p=av_packet_alloc(),*held_pkt=av_packet_alloc();AVFrame *f=av_frame_alloc(),*held=av_frame_alloc();
    if(!codec||!c||!p||!held_pkt||!f||!held)return 2;
    c->get_buffer2=get_frame;c->thread_count=1;c->sample_rate=hz;c->bits_per_coded_sample=bits;
    if(ch){av_channel_layout_default(&c->ch_layout,ch);c->extradata=av_mallocz(1+AV_INPUT_BUFFER_PADDING_SIZE);c->extradata_size=1;}
    int rc=avcodec_open2(c,codec,NULL);fprintf(stderr,"OPEN %d %d\n",rc,ch);if(rc<0)goto close;
    uint8_t length[4];track=1;
    for(step=0;fread(length,1,4,stdin)==4;step++){
        int n=(int)AV_RB32(length);uint8_t *bytes=av_mallocz((size_t)n+AV_INPUT_BUFFER_PADDING_SIZE);
        if(!bytes||fread(bytes,1,n,stdin)!=(size_t)n)return 2;
        p->buf=av_buffer_create(bytes,n+AV_INPUT_BUFFER_PADDING_SIZE,free_packet,NULL,0);if(!p->buf)return 2;
        p->data=bytes;p->size=n;input_new++;
        if(!step && av_packet_ref(held_pkt,p)<0)return 2;
        if(direct){
            for(int repeat=0;repeat<65536 && p->size;repeat++){
                int got=0,left=p->size;
                rc=ffcodec(codec)->cb.decode(c,f,&got,p);
                report(c,f,left,rc,got);
                if(rc>=0 && got && remember(f,held)<0)return 2;
                av_frame_unref(f);
                if(rc<0 || (!rc&&!got))break;
                if(rc>left)return 2;
                p->data+=rc;p->size-=rc;
            }
        }else{
            rc=avcodec_send_packet(c,p);fprintf(stderr,"SEND %d %d\n",step,rc);
            if(rc>=0)receive(c,f,held,65536);
        }
        av_packet_unref(p);
    }
    if(direct){
        for(int i=0;i<65536;i++){
            int got=0;AVPacket empty={0};rc=ffcodec(codec)->cb.decode(c,f,&got,&empty);
            report(c,f,0,rc,got);
            if(rc>=0 && got && remember(f,held)<0)return 2;
            av_frame_unref(f);
            if(rc<0 || !got)break;
        }
    }else{
        rc=avcodec_send_packet(c,NULL);fprintf(stderr,"DRAIN %d\n",rc);if(rc>=0)receive(c,f,held,65536);
    }
close:
    avcodec_free_context(&c);
    fprintf(stderr,"CLOSE %d %d %d %d %d %d\n",input_new,input_free,planes_new,planes_free,allocations,releases);
    if(held->buf[0])emit(held);
    if(held_pkt->buf){uint8_t len[4];AV_WB32(len,held_pkt->size);fwrite(len,1,4,stdout);fwrite(held_pkt->data,1,held_pkt->size,stdout);}
    av_frame_free(&held);av_frame_free(&f);av_packet_free(&held_pkt);av_packet_free(&p);
    fprintf(stderr,"RELEASE %d %d %d %d %d %d\n",input_new,input_free,planes_new,planes_free,allocations,releases);
    return input_new!=input_free || planes_new!=planes_free || allocations!=releases;
}
