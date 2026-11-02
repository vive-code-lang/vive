/* Count four full SubRip AVFormat lifetimes and retain literal caller-owned packet data. */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavformat/avformat.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

typedef struct { const uint8_t *data; size_t size; } Input;
typedef struct { uint8_t *data; size_t capacity, size; uint64_t packets, sides; } Wire;
static int pull(void *opaque,uint8_t *dst,int n)
{
    Input *in=opaque;if(!in->size)return AVERROR_EOF;
    if((size_t)n>in->size)n=(int)in->size;
    memcpy(dst,in->data,n);in->data+=n;in->size-=n;return n;
}
static void append(Wire *w,const void *p,size_t n)
{
    assert(n<=w->capacity-w->size);
    if(n)memcpy(w->data+w->size,p,n);
    w->size+=n;
}
static void word(Wire *w,uint64_t x)
{
    uint8_t data[8];for(unsigned k=0;k<8;k++)data[k]=(uint8_t)(x>>(k*8));append(w,data,sizeof(data));
}
static void packet(Wire *w,const AVPacket *p)
{
    word(w,p->pts);word(w,p->dts);word(w,p->duration);word(w,p->pos);word(w,p->flags);
    word(w,p->stream_index);word(w,p->size);append(w,p->data,p->size);word(w,p->side_data_elems);
    for(int i=0;i<p->side_data_elems;i++){
        const AVPacketSideData *s=&p->side_data[i];word(w,s->type);word(w,s->size);append(w,s->data,s->size);
    }
}
static void once(const AVInputFormat *fmt,const uint8_t *data,size_t n,unsigned expected,Wire *w)
{
    Input in={data,n};AVFormatContext *f=avformat_alloc_context();
    AVIOContext *io=avio_alloc_context(av_malloc(4096),4096,0,&in,pull,NULL,NULL);
    AVPacket *p=av_packet_alloc(),*first=av_packet_alloc(),*side=av_packet_alloc();
    assert(f&&io&&p&&first&&side);f->pb=io;f->flags|=AVFMT_FLAG_CUSTOM_IO;
    int ret=avformat_open_input(&f,NULL,fmt,NULL);word(w,ret);assert(!ret && f->nb_streams==1);
    AVStream *s=f->streams[0];word(w,s->codecpar->codec_id);word(w,s->time_base.num);word(w,s->time_base.den);
    unsigned count=0;
    while((ret=av_read_frame(f,p))>=0){
        if(!count)assert(!av_packet_ref(first,p));
        if(p->side_data_elems&&!side->buf)assert(!av_packet_ref(side,p));
        count++;w->packets++;w->sides+=p->side_data_elems;packet(w,p);av_packet_unref(p);
    }
    assert(ret==AVERROR_EOF && count==expected);word(w,ret);
    int64_t seek[]={0,5000,250000};
    for(unsigned i=0;i<sizeof(seek)/sizeof(*seek);i++){
        ret=avformat_seek_file(f,0,INT64_MIN,seek[i],INT64_MAX,0);word(w,ret);assert(!ret);
        ret=av_read_frame(f,p);word(w,ret);
        if(!ret){packet(w,p);av_packet_unref(p);}
    }
    avformat_close_input(&f);assert(first->buf);packet(w,first);word(w,side->buf!=NULL);
    if(side->buf)packet(w,side);
    av_packet_free(&side);av_packet_free(&first);av_packet_free(&p);av_freep(&io->buffer);avio_context_free(&io);
}
int main(int argc,char **argv)
{
    if(argc!=3)return 2;const AVInputFormat *fmt=av_find_input_format("srt");assert(fmt);
    FILE *file=fopen(argv[1],"rb");assert(file && !fseek(file,0,SEEK_END));long n=ftell(file);
    assert(n>0 && !fseek(file,0,SEEK_SET));uint8_t *data=av_malloc(n);
    assert(data && fread(data,1,n,file)==(size_t)n && !fclose(file));
    unsigned expected=atoi(argv[2]);Wire w={.capacity=4*1024*1024};w.data=av_malloc(w.capacity);assert(w.data);
    errno=EILSEQ;feclearexcept(FE_ALL_EXCEPT);
    CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;
    for(unsigned i=0;i<4;i++)once(fmt,data,n,expected,&w);
    CALLGRIND_STOP_INSTRUMENTATION;
    int err=errno,fe=fetestexcept(FE_ALL_EXCEPT);
    printf("opens=4 packets=%"PRIu64" sides=%"PRIu64" bytes=%zu errno=%d exceptions=%d\n",w.packets,w.sides,w.size,err,fe);
    assert(fwrite(w.data,1,w.size,stdout)==w.size);
    av_free(w.data);av_free(data);return 0;
}
