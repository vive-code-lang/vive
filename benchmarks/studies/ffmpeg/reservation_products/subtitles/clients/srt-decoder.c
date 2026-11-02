/* Count genuine FFmpeg decode lifetimes after the original AVPackets have been retained. */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct {
    AVPacket *packets[64];
    AVCodecParameters *parameters;
    AVRational time_base;
    unsigned n;
} Movie;
typedef struct {
    uint8_t bytes[256 * 1024];
    size_t len;
} Outcome;
static void put(Outcome *result,const void *p,size_t n)
{
    assert(n<=sizeof(result->bytes)-result->len);
    memcpy(result->bytes+result->len,p,n);
    result->len+=n;
}
static void word(Outcome *o,uint64_t n)
{
    uint8_t bytes[8];
    for(unsigned i=0;i<8;i++)bytes[i]=n>>(8*i);
    put(o,bytes,sizeof(bytes));
}
static Movie input(const char *name)
{
    Movie m={0};
    AVFormatContext *f=NULL;
    AVPacket *p=av_packet_alloc();
    assert(!avformat_open_input(&f,name,av_find_input_format("srt"),NULL));
    int stream=av_find_best_stream(f,AVMEDIA_TYPE_SUBTITLE,-1,-1,NULL,0),ret;
    assert(stream>=0 && p);
    m.parameters=avcodec_parameters_alloc();
    assert(m.parameters && !avcodec_parameters_copy(m.parameters,f->streams[stream]->codecpar));
    m.time_base=f->streams[stream]->time_base;
    while((ret=av_read_frame(f,p))>=0){
        if(p->stream_index==stream){assert(m.n<64 && (m.packets[m.n]=av_packet_clone(p)));m.n++;}
        av_packet_unref(p);
    }
    assert(ret==AVERROR_EOF);av_packet_free(&p);avformat_close_input(&f);return m;
}
static void lifetime(const Movie *m,unsigned round,Outcome *out,const char *alias)
{
    const AVCodec *decoder=avcodec_find_decoder_by_name(alias);
    AVCodecContext *ctx=avcodec_alloc_context3(decoder);
    assert(ctx && !avcodec_parameters_to_context(ctx,m->parameters));
    ctx->pkt_timebase=m->time_base;ctx->flags|=AV_CODEC_FLAG_BITEXACT;
    if(round&1)ctx->flags2|=AV_CODEC_FLAG2_RO_FLUSH_NOOP;
    assert(!avcodec_open2(ctx,decoder,NULL));
    AVSubtitle held[64];int gots[64],returns[64];
    for(unsigned i=0;i<m->n;i++){
        if(i==m->n/2)avcodec_flush_buffers(ctx);
        returns[i]=avcodec_decode_subtitle2(ctx,&held[i],&gots[i],m->packets[i]);
        assert(returns[i]==m->packets[i]->size && gots[i] && held[i].num_rects==1);
    }
    avcodec_free_context(&ctx);
    /* Serialize the real retained rectangles only after the native codec has gone. */
    for(unsigned i=0;i<m->n;i++){
        AVSubtitle *s=&held[i];
        word(out,returns[i]);word(out,gots[i]);word(out,s->pts);word(out,s->format);
        word(out,s->start_display_time);word(out,s->end_display_time);word(out,s->num_rects);
        for(unsigned j=0;j<s->num_rects;j++){
            AVSubtitleRect *r=s->rects[j];size_t n=strlen(r->ass);
            word(out,r->type);word(out,n);put(out,r->ass,n);
        }
        avsubtitle_free(s);
    }
}
int main(int argc,char **argv)
{
    if(argc!=5)return 2;
    av_log_set_level(AV_LOG_ERROR);
    Movie movie=input(argv[1]);assert(movie.n==(unsigned)atoi(argv[2]));
    unsigned rounds=atoi(argv[3]);Outcome *out=calloc(1,sizeof(*out));assert(out);
    feclearexcept(FE_ALL_EXCEPT);errno=EILSEQ;
    CALLGRIND_START_INSTRUMENTATION;
    for(unsigned r=0;r<rounds;r++)lifetime(&movie,r,out,argv[4]);
    CALLGRIND_STOP_INSTRUMENTATION;
    int error=errno,fp=fetestexcept(FE_ALL_EXCEPT);
    printf("rounds=%u packets=%u bytes=%zu errno=%d exceptions=%d\n",rounds,movie.n,out->len,error,fp);
    assert(fwrite(out->bytes,1,out->len,stdout)==out->len);
    free(out);for(unsigned i=0;i<movie.n;i++)av_packet_free(&movie.packets[i]);avcodec_parameters_free(&movie.parameters);return 0;
}
