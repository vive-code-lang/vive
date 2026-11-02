/* Four registered encoder lifetimes over caller-owned, genuinely decoded subtitles. */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct {
    AVSubtitle events[64];
    int count, header_size;
    uint8_t *header;
} Movie;
typedef struct { size_t length; uint8_t data[262144]; } Outcome;

static void append(Outcome *o,const void *data,size_t n)
{
    assert(n<=sizeof(o->data)-o->length);
    memcpy(&o->data[o->length],data,n);o->length+=n;
}
static void word(Outcome *o,uint64_t n)
{
    uint8_t x[8];
    for(unsigned i=0;i<8;i++)x[i]=n>>(8*i);
    append(o,x,sizeof(x));
}
static Movie read_movie(const char *file)
{
    Movie m={0}; AVFormatContext *f=NULL; AVPacket *p=av_packet_alloc();
    assert(p && avformat_open_input(&f,file,NULL,NULL)==0);
    int stream=av_find_best_stream(f,AVMEDIA_TYPE_SUBTITLE,-1,-1,NULL,0);
    assert(stream>=0);
    const AVCodec *codec=avcodec_find_decoder(f->streams[stream]->codecpar->codec_id);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    assert(ctx && avcodec_parameters_to_context(ctx,f->streams[stream]->codecpar)==0);
    ctx->pkt_timebase=f->streams[stream]->time_base;
    assert(avcodec_open2(ctx,codec,NULL)==0);
    m.header_size=ctx->subtitle_header_size;
    m.header=av_memdup(ctx->subtitle_header,m.header_size);
    assert(m.header && m.header_size>0);
    int rc;
    while((rc=av_read_frame(f,p))>=0) {
        if(p->stream_index==stream) {
            int got=0;
            assert(m.count<64);
            assert(avcodec_decode_subtitle2(ctx,&m.events[m.count],&got,p)>=0);
            if(got)m.count++;
            else avsubtitle_free(&m.events[m.count]);
        }
        av_packet_unref(p);
    }
    assert(rc==AVERROR_EOF);av_packet_free(&p);avcodec_free_context(&ctx);avformat_close_input(&f);return m;
}
static void lifetime(Movie *m,Outcome *out,const char *alias)
{
    const AVCodec *cc=avcodec_find_encoder_by_name(alias);
    AVCodecContext *ctx=avcodec_alloc_context3(cc);
    assert(cc && ctx);
    ctx->time_base=(AVRational){1,1000};ctx->flags|=AV_CODEC_FLAG_BITEXACT;
    ctx->subtitle_header_size=m->header_size;
    ctx->subtitle_header=av_mallocz((size_t)m->header_size+AV_INPUT_BUFFER_PADDING_SIZE);
    assert(ctx->subtitle_header);memcpy(ctx->subtitle_header,m->header,m->header_size);
    assert(avcodec_open2(ctx,cc,NULL)==0);
    for(int i=0;i<m->count;i++) {
        uint8_t buf[8192];int ret=avcodec_encode_subtitle(ctx,buf,sizeof(buf),&m->events[i]);
        assert(ret>=0 && ret<(int)sizeof(buf));word(out,ret);append(out,buf,ret);
    }
    word(out,ctx->frame_num);avcodec_flush_buffers(ctx);word(out,ctx->frame_num);avcodec_free_context(&ctx);
    for(int i=0;i<m->count;i++) {
        AVSubtitle *s=&m->events[i];word(out,s->pts);word(out,s->start_display_time);word(out,s->end_display_time);word(out,s->num_rects);
        for(unsigned j=0;j<s->num_rects;j++) {
            AVSubtitleRect *r=s->rects[j];word(out,r->type);size_t n=strlen(r->ass);word(out,n);append(out,r->ass,n);
        }
        avsubtitle_free(s);
    }
}
int main(int argc,char **argv)
{
    assert(argc==4);Movie m[4];Outcome *out=av_mallocz(sizeof(*out));
    assert(out);int expected=atoi(argv[2]);
    for(int i=0;i<4;i++){m[i]=read_movie(argv[1]);assert(m[i].count==expected);}
    errno=EILSEQ;feclearexcept(FE_ALL_EXCEPT);
    CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;
    for(int i=0;i<4;i++)lifetime(&m[i],out,argv[3]);
    CALLGRIND_STOP_INSTRUMENTATION;
    int err=errno,fe=fetestexcept(FE_ALL_EXCEPT);
    printf("rounds=4 cues=%d bytes=%zu errno=%d exceptions=%d\n",expected,out->length,err,fe);
    assert(fwrite(out->data,1,out->length,stdout)==out->length);
    for(int i=0;i<4;i++)av_free(m[i].header);av_free(out);return 0;
}
