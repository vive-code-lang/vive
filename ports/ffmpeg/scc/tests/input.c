/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/subtitles.h"
#include "libavutil/bprint.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"

static const char *fault;
static int streams, inserts, failures;
AVStream *__real_avformat_new_stream(AVFormatContext *,const AVCodec *);
AVStream *__wrap_avformat_new_stream(AVFormatContext *f,const AVCodec *c){
    streams++;if(!strcmp(fault,"stream")){failures++;return NULL;}return __real_avformat_new_stream(f,c);
}
AVPacket *__real_ff_subtitles_queue_insert(FFDemuxSubtitlesQueue *,const uint8_t *,size_t,int);
AVPacket *__wrap_ff_subtitles_queue_insert(FFDemuxSubtitlesQueue *q,const uint8_t *p,size_t n,int merge){
    inserts++;
    if((!strcmp(fault,"insert1")&&inserts==1)||(!strcmp(fault,"insert2")&&inserts==2)||(!strcmp(fault,"insert3")&&inserts==3)){
        failures++;return NULL;
    }
    return __real_ff_subtitles_queue_insert(q,p,n,merge);
}
static void hex(const void *p,size_t n){const uint8_t *s=p;for(size_t i=0;i<n;i++)printf("%02x",s[i]);putchar('\n');}
static void packet(const char *how,const AVPacket *p){
    printf("%s pos=%"PRId64" pts=%"PRId64" dts=%"PRId64" duration=%"PRId64" size=%d ",how,p->pos,p->pts,p->dts,p->duration,p->size);hex(p->data,p->size);
}
static void sub(const char *how,const AVSubtitle *s){
    printf("%s pts=%"PRId64" begin=%u end=%u rects=%u\n",how,s->pts,s->start_display_time,s->end_display_time,s->num_rects);
    for(unsigned n=0;n<s->num_rects;n++){AVSubtitleRect *r=s->rects[n];printf("rect %d ",r->type);hex(r->ass,strlen(r->ass));}
}
static void seek(AVFormatContext *s,AVPacket *p,int stream,int64_t lo,int64_t at,int64_t hi,int flags){
    int r=avformat_seek_file(s,stream,lo,at,hi,flags);printf("seek %d %"PRId64"/%"PRId64"/%"PRId64" flags=%d ret=%d\n",stream,lo,at,hi,flags,r);
    if(!r){r=av_read_frame(s,p);printf("read-after-seek %d\n",r);if(r>=0){packet("landed",p);av_packet_unref(p);}}
}
static int probe(const char *file,const char *type){
    FILE *fp=fopen(file,"rb");assert(fp&&!fseek(fp,0,SEEK_END));size_t n=ftell(fp);rewind(fp);
    uint8_t *bytes=av_mallocz(n+AVPROBE_PADDING_SIZE);assert(bytes&&fread(bytes,1,n,fp)==n);fclose(fp);
    AVProbeData pd={.filename="",.buf=bytes,.buf_size=n};int score=0;const AVInputFormat *selected=av_find_input_format(type);
    int raw=ffifmt(selected)->read_probe(&pd);const AVInputFormat *auto_fmt=av_probe_input_format3(&pd,1,&score);
    printf("registered %s %d system %s %d\n",selected->name,raw,auto_fmt?auto_fmt->name:"none",score);av_free(bytes);return 0;
}
int main(int argc,char **argv){
    assert(argc==5);const char *film=argv[1],*type="scc",*mode=argv[2];fault=argv[3];
    if(!strcmp(mode,"probe"))return probe(film,type);
    AVFormatContext *f=NULL;AVCodecContext *d=NULL;AVPacket *p=av_packet_alloc(),*held=av_packet_alloc();assert(p&&held);
    AVSubtitle keep={0};int have_sub=0,got,opened=0;AVDictionary *opts=NULL;
    int ret=avformat_open_input(&f,film,!strcmp(mode,"auto")?NULL:av_find_input_format(type),&opts);
    printf("open %d leftover=%d\n",ret,av_dict_count(opts));av_dict_free(&opts);if(ret<0)goto done;
    AVStream *st=f->streams[0];const AVCodec *codec=avcodec_find_decoder(st->codecpar->codec_id);assert(codec);
    printf("stream %s codec=%s tb=%d/%d streams=%u\n",f->iformat->name,codec->name,st->time_base.num,st->time_base.den,f->nb_streams);
    if(strcmp(mode,"format")){
        d=avcodec_alloc_context3(codec);assert(d&&!avcodec_parameters_to_context(d,st->codecpar));d->pkt_timebase=st->time_base;
        if(strcmp(argv[4],"default"))av_dict_set(&opts,"sub_charenc",argv[4],0);
        ret=avcodec_open2(d,codec,&opts);av_dict_free(&opts);printf("codec-open %d\n",ret);
        if(ret<0)goto done;opened=1;
        printf("original codec subtitle header %d ",d->subtitle_header_size);hex(d->subtitle_header,d->subtitle_header_size);
    }
    int n=0;while((ret=av_read_frame(f,p))>=0){
        packet("packet",p);if(!n)assert(!av_packet_ref(held,p));n++;
        if(opened){AVSubtitle s={0};ret=avcodec_decode_subtitle2(d,&s,&got,p);printf("decode %d got=%d\n",ret,got);
            if(got){sub("decoded",&s);if(!have_sub){keep=s;have_sub=1;}else avsubtitle_free(&s);}}
        av_packet_unref(p);
    }
    printf("end %d packets=%d\n",ret,n);
    seek(f,p,0,INT64_MIN,0,INT64_MAX,0);seek(f,p,0,10,65,300,0);seek(f,p,0,10,2,300,0);seek(f,p,-1,INT64_MIN,1000000,INT64_MAX,0);seek(f,p,0,INT64_MIN,2,INT64_MAX,AVSEEK_FLAG_FRAME);
    if(opened&&held->buf){avcodec_flush_buffers(d);AVSubtitle r={0};ret=avcodec_decode_subtitle2(d,&r,&got,held);printf("after-flush %d %d\n",ret,got);if(got){sub("reset",&r);avsubtitle_free(&r);}}
done:
    avformat_close_input(&f);avcodec_free_context(&d);
    if(held->buf)packet("retained-after-close",held);
    if(have_sub){sub("owned-after-close",&keep);avsubtitle_free(&keep);}
    av_packet_free(&held);av_packet_free(&p);
    printf("ownership stream=%d insert=%d failures=%d\n",streams,inserts,failures);
    return 0;
}
