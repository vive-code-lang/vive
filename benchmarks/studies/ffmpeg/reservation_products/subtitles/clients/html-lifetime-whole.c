/* Count the original shared HTML entry inside real AVCodec subtitle lifetimes. */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/htmlsubtitles.h"
#include "libavformat/avformat.h"

static unsigned visits,measuring;
int __real_ff_htmlmarkup_to_ass(void *,AVBPrint *,const char *);
int __wrap_ff_htmlmarkup_to_ass(void *ctx,AVBPrint *buf,const char *src)
{
    if(!measuring)return __real_ff_htmlmarkup_to_ass(ctx,buf,src);
    ++visits;return __real_ff_htmlmarkup_to_ass(ctx,buf,src);
}

static void word(uint64_t n)
{
    uint8_t p[8];for(unsigned i=0;i<8;i++)p[i]=n>>(i*8);assert(fwrite(p,1,8,stdout)==8);
}

int main(int argc,char **argv)
{
    if(argc!=5)return 2;
    const char *film=argv[1],*alias=argv[2],*demux=!strcmp(alias,"sami")?"sami":"srt";
    unsigned expected=(unsigned)strtoul(argv[3],NULL,10),rounds=(unsigned)strtoul(argv[4],NULL,10);
    AVFormatContext *f=NULL;AVPacket *p=av_packet_alloc(),**packets=av_calloc(expected,sizeof(*packets));
    av_log_set_level(AV_LOG_ERROR);assert(p&&packets&&!avformat_open_input(&f,film,av_find_input_format(demux),NULL));
    int st=av_find_best_stream(f,AVMEDIA_TYPE_SUBTITLE,-1,-1,NULL,0),end;unsigned n=0;assert(st>=0);
    AVCodecParameters *params=avcodec_parameters_alloc();assert(params&&!avcodec_parameters_copy(params,f->streams[st]->codecpar));AVRational tb=f->streams[st]->time_base;
    while((end=av_read_frame(f,p))>=0){if(p->stream_index==st){assert(n<expected);packets[n]=av_packet_clone(p);assert(packets[n++]);}av_packet_unref(p);}
    assert(end==AVERROR_EOF&&n==expected);av_packet_free(&p);avformat_close_input(&f);
    CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;
    for(unsigned r=0;r<rounds;r++){
        CALLGRIND_TOGGLE_COLLECT;
        const AVCodec *co=avcodec_find_decoder_by_name(alias);AVCodecContext *ctx=avcodec_alloc_context3(co);assert(ctx&&!avcodec_parameters_to_context(ctx,params));
        ctx->pkt_timebase=tb;ctx->flags|=AV_CODEC_FLAG_BITEXACT;if(r&1)ctx->flags2|=AV_CODEC_FLAG2_RO_FLUSH_NOOP;assert(!avcodec_open2(ctx,co,NULL));
        CALLGRIND_TOGGLE_COLLECT;
        AVSubtitle *held=av_calloc(n,sizeof(*held));assert(held);unsigned before=visits;
        for(unsigned i=0;i<n;i++){
            if(i==n/2){CALLGRIND_TOGGLE_COLLECT;avcodec_flush_buffers(ctx);CALLGRIND_TOGGLE_COLLECT;}
            int got=99;errno=EILSEQ;feclearexcept(FE_ALL_EXCEPT);measuring=1;
            CALLGRIND_TOGGLE_COLLECT;int ret=avcodec_decode_subtitle2(ctx,&held[i],&got,packets[i]);int err=errno;CALLGRIND_TOGGLE_COLLECT;int fp=fetestexcept(FE_ALL_EXCEPT);measuring=0;
            word(ret);word(got);word(err);word(fp);
        }
        CALLGRIND_TOGGLE_COLLECT;avcodec_free_context(&ctx);CALLGRIND_TOGGLE_COLLECT;
        for(unsigned i=0;i<n;i++){
            AVSubtitle *sub=&held[i];word(sub->pts);word(sub->start_display_time);word(sub->end_display_time);word(sub->num_rects);
            for(unsigned j=0;j<sub->num_rects;j++){AVSubtitleRect *rect=sub->rects[j];word(rect->type);size_t k=rect->ass?strlen(rect->ass):0;word(k);if(k)assert(fwrite(rect->ass,1,k,stdout)==k);}
            CALLGRIND_TOGGLE_COLLECT;avsubtitle_free(sub);CALLGRIND_TOGGLE_COLLECT;
        }
        av_free(held);word(visits-before);
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    fprintf(stderr,"retained %u packets, %u complete AVCodec contexts, %u shared HTML invocations\n",n,rounds,visits);
    for(unsigned i=0;i<n;i++)av_packet_free(&packets[i]);av_free(packets);avcodec_parameters_free(&params);return 0;
}
