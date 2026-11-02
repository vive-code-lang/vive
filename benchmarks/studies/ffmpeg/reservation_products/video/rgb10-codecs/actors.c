/* Exercise every R210-family AVCodec registration with real overlapping AVBuffers.
 * Print only stable fields, retained bytes and the actual positions of released refs. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/buffer.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct History {
    AVBufferRef *backing;
    int layout, flags, kind, tag, width, height;
    int frames, packets, released, views;
} History;

enum { BYTES=32768 };
static const enum AVCodecID ids[]={AV_CODEC_ID_R210,AV_CODEC_ID_R10K,AV_CODEC_ID_AVRP};
static const unsigned tags[]={0, MKTAG('R','1','0','k'), MKTAG('r','1','0',' '), MKTAG('r','2','1','0'), MKTAG('A','V','r','p')};
static void destroy(void *opaque,uint8_t *data)
{
    History *h=opaque;h->released++;av_free(data);
}
typedef struct Owner { History *h; AVBufferRef *parent; } Owner;
static void close_view(void *opaque,uint8_t *data)
{
    Owner *o=opaque;o->h->views++;av_buffer_unref(&o->parent);av_free(o);
}
static AVBufferRef *view(History *h,unsigned at,unsigned n)
{
    Owner *o=av_mallocz(sizeof(*o));o->h=h;o->parent=av_buffer_ref(h->backing);
    return av_buffer_create(h->backing->data+at,n,close_view,o,0);
}
static unsigned plane_at(const History *h,int channel)
{
    static const unsigned base[]={4096,8192,12288}; /* G, B, R */
    if(h->layout==2)return 4096+channel*3;
    if(h->layout==3)return 4096;
    return base[channel]+(h->layout==8);
}
static unsigned wire_at(const History *h,int shared)
{
    return (shared && (h->layout==4 || h->layout==5 || h->layout==6)) ? 12284 : 512+(h->layout==8);
}
static void bind_planes(History *h,AVFrame *f)
{
    for(int c=0;c<3;c++){
        unsigned w=h->width*2,step=w+12+c*2,cap=step*(h->height-1)+w;
        if(h->layout==7 && c==2)cap-=3;
        unsigned start=plane_at(h,c);
        f->buf[c]=view(h,start,cap);
        int neg=(h->layout==1 || h->layout==5) && c!=1;
        f->linesize[c]=neg ? -(int)step : (int)step;
        f->data[c]=f->buf[c]->data+(neg ? step*(h->height-1) : 0);
    }
}
static int get_frame(AVCodecContext *ctx,AVFrame *f,int flags)
{
    History *h=ctx->opaque;h->frames++;
    if(h->layout==9 && h->frames==1)return AVERROR(ENOMEM);
    bind_planes(h,f);
    return 0;
}
static int get_packet(AVCodecContext *ctx,AVPacket *p,int flags)
{
    History *h=ctx->opaque;h->packets++;
    if(h->layout==9 && h->packets==1)return AVERROR(ENOMEM);
    int pos=wire_at(h,h->flags);
    unsigned wanted=p->size+AV_INPUT_BUFFER_PADDING_SIZE;
    p->buf=view(h,pos,wanted);p->data=p->buf->data;
    return 0;
}
static int words(History *h,int t,uint8_t *p,int declared)
{
    unsigned stride=h->kind==1?h->width:(h->width+63)&~63u;
    unsigned size=stride*4*h->height;
    int reversed=(tags[h->tag]&0xffffff)==MKTAG('r','1','0',0);
    int le=h->kind==2 || reversed || (h->tag==1 && declared==1);
    for(int y=0;y<h->height;y++){
        for(int x=0;x<h->width;x++){
            unsigned r=(x*97+y*241+73+t*377)&1023,g=(x*261+y*57+113+t*199)&1023,b=(x*43+y*191+9+t*271)&1023;
            uint32_t v=h->kind==0 ? (r<<20)|(g<<10)|b : reversed ? r|(g<<10)|(b<<20) : (r<<22)|(g<<12)|(b<<2);
            if(le)AV_WL32(p+4*(y*stride+x),v);else AV_WB32(p+4*(y*stride+x),v);
        }
    }
    memset(p+size,0,AV_INPUT_BUFFER_PADDING_SIZE);
    return size;
}
static void print_frame(const AVFrame *f)
{
    printf("frame %lld %d %d %d\n",(long long)f->pts,f->width,f->height,f->format);
    for(int c=0;c<3;c++)
        for(int y=0;y<f->height;y++)
            fwrite(f->data[c]+(ptrdiff_t)y*f->linesize[c],1,f->width*2,stdout);
}
static int decode(History *h,int extra)
{
    AVCodecContext *ctx=avcodec_alloc_context3(avcodec_find_decoder(ids[h->kind]));
    ctx->codec_tag=tags[h->tag];ctx->width=h->width;ctx->height=h->height;ctx->thread_count=1;
    ctx->opaque=h;ctx->get_buffer2=get_frame;
    if(extra){
        ctx->extradata_size=extra==3?11:12;ctx->extradata=av_mallocz(ctx->extradata_size+AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(ctx->extradata+4,extra==4?"DpxX":"DpxE",4);ctx->extradata[11]=extra==2?1:0;
    }
    int open=avcodec_open2(ctx,ctx->codec,NULL);printf("open %d %d %d\n",open,ctx->pix_fmt,ctx->bits_per_raw_sample);if(open<0)return 3;
    AVFrame *held=NULL,*out=av_frame_alloc();
    for(int t=0;t<2;t++){
        AVPacket *p=av_packet_alloc();unsigned pos=wire_at(h,1);
        int n=words(h,t,h->backing->data+pos,extra);
        if(h->flags){
            p->buf=av_buffer_ref(h->backing);p->data=h->backing->data+pos;p->size=n;
        }else{
            if(av_new_packet(p,n)<0)return 4;
            memcpy(p->data,h->backing->data+pos,n);
        }
        if(h->layout==10 && !t)p->size=4;
        p->pts=515+t;
        int sent=avcodec_send_packet(ctx,p);av_packet_free(&p);int got=avcodec_receive_frame(ctx,out);
        printf("decode %d %d %d %d\n",t,sent,got,h->frames);
        if(got==0){print_frame(out);if(!held)held=av_frame_clone(out);av_frame_unref(out);}
    }
    avcodec_free_context(&ctx);av_frame_free(&out);
    if(held){printf("after-close\n");print_frame(held);av_frame_free(&held);}
    return 0;
}
static int encode(History *h)
{
    AVCodecContext *ctx=avcodec_alloc_context3(avcodec_find_encoder(ids[h->kind]));
    ctx->width=h->width;ctx->height=h->height;ctx->pix_fmt=AV_PIX_FMT_GBRP10;ctx->time_base=(AVRational){1,25};ctx->thread_count=1;
    ctx->opaque=h;ctx->get_encode_buffer=get_packet;
    int open=avcodec_open2(ctx,ctx->codec,NULL);printf("open %d %d %lld\n",open,ctx->bits_per_coded_sample,(long long)ctx->bit_rate);if(open<0)return 3;
    AVPacket *held=NULL,*out=av_packet_alloc();AVFrame *old=NULL;
    for(int t=0;t<2;t++){
        AVFrame *f=av_frame_alloc();f->format=ctx->pix_fmt;f->width=ctx->width;f->height=ctx->height;f->pts=515+t;bind_planes(h,f);
        for(int c=0;c<3;c++)for(int y=0;y<h->height;y++)for(int x=0;x<h->width;x++){
            uint16_t word=((x*571+y*127+c*331+t*211)&1023) | ((x==2&&y==1)?0xe400:0);
            AV_WN16(f->data[c]+y*f->linesize[c]+2*x,word);
        }
        int sent=avcodec_send_frame(ctx,f);if(!old)old=av_frame_clone(f);av_frame_free(&f);
        int got=avcodec_receive_packet(ctx,out);printf("encode %d %d %d %d\n",t,sent,got,h->packets);
        if(got==0){
            printf("packet %d %lld %d\n",out->size,(long long)out->pts,out->flags);
            fwrite(out->data,1,out->size,stdout);if(!held)held=av_packet_clone(out);av_packet_unref(out);
        }
    }
    avcodec_free_context(&ctx);av_packet_free(&out);
    if(held){printf("after-close %d\n",held->size);fwrite(held->data,1,held->size,stdout);av_packet_free(&held);}
    if(old){print_frame(old);av_frame_free(&old);}
    return 0;
}
int main(int argc,char **argv)
{
    if(argc!=7)return 2;
    History h={0};int encoding=atoi(argv[1]);
    h.kind=atoi(argv[2]);h.tag=atoi(argv[3]);h.layout=atoi(argv[4]);h.flags=atoi(argv[5]);int extra=atoi(argv[6]);
    h.width=7;h.height=3;
    uint8_t *mem=av_malloc(BYTES);memset(mem,0x39,BYTES);h.backing=av_buffer_create(mem,BYTES,destroy,&h,0);
    int ret=encoding?encode(&h):decode(&h,extra);
    printf("physical\n");fwrite(h.backing->data,1,16384,stdout);
    av_buffer_unref(&h.backing);printf("closed %d %d\n",h.released,h.views);
    return ret||ferror(stdout);
}
