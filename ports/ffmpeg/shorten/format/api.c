/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"

typedef struct {const uint8_t *data;int size,pos,chunk,seekable,reads,seeks;} Memory;
static int active,step,streams_new,streams_free,packets_new,packets_free;
static AVCodecParameters *parameters;static const char *fault;
static int fail(const char *name){return active && !strcmp(fault,name);}

AVStream *avformat_new_stream(AVFormatContext *,const AVCodec *);
AVStream *shorten_test_avformat_new_stream(AVFormatContext *s,const AVCodec *codec)
{
    if(fail("streambefore"))return NULL;
    AVStream *st=avformat_new_stream(s,codec);
    if(st && active){parameters=st->codecpar;streams_new++;}
    return fail("streamafter") ? NULL : st;
}
void avcodec_parameters_free(AVCodecParameters **);
void shorten_test_avcodec_parameters_free(AVCodecParameters **p)
{
    if(*p && *p==parameters){parameters=NULL;streams_free++;}
    avcodec_parameters_free(p);
}
static void drop_packet(void *opaque,uint8_t *data)
{
    AVBufferRef *parent=opaque;av_buffer_unref(&parent);packets_free++;
}
int av_new_packet(AVPacket *,int);
int shorten_test_av_new_packet(AVPacket *p,int n)
{
    if(step==1 && fail("packetbefore"))return AVERROR(ENOMEM);
    int rc=av_new_packet(p,n);
    if(!rc && active){
        AVBufferRef *old=p->buf;
        p->buf=av_buffer_create(old->data,old->size,drop_packet,old,0);
        if(!p->buf){p->buf=old;return AVERROR(ENOMEM);}
        packets_new++;
    }
    if(!rc && step==1 && fail("packetafter"))return AVERROR(ENOMEM);
    return rc;
}
int avio_read_partial(AVIOContext *,unsigned char *,int);
int shorten_test_avio_read_partial(AVIOContext *io,unsigned char *data,int n)
{
    int ret=step==1 && fail("readbefore")?AVERROR(EIO):avio_read_partial(io,data,n);
    if(ret>=0 && step==1 && fail("readafter"))ret=AVERROR(EIO);
    if(active)fprintf(stderr,"READ %d %d %d\n",step,n,ret);
    return ret;
}
static int read_mem(void *opaque,uint8_t *dst,int size)
{
    Memory *m=opaque;int n=FFMIN(size,FFMIN(m->chunk,m->size-m->pos));
    if(n==0)return fail("endio")?AVERROR(EIO):AVERROR_EOF;
    memcpy(dst,m->data+m->pos,n);m->pos+=n;m->reads++;return n;
}
static int64_t seek_mem(void *opaque,int64_t offset,int whence)
{
    Memory *m=opaque;whence&=~AVSEEK_FORCE;
    if(whence==AVSEEK_SIZE)return m->size;
    if(!m->seekable)return AVERROR(ESPIPE);
    int64_t pos=offset+(whence==SEEK_SET?0:whence==SEEK_END?m->size:m->pos);
    if(pos<0 || pos>m->size)return AVERROR(EIO);
    m->pos=pos;m->seeks++;return pos;
}
static void emit(const AVPacket *pkt)
{
    uint8_t n[4];AV_WB32(n,pkt->size);fwrite(n,1,4,stdout);if(pkt->size)fwrite(pkt->data,1,pkt->size,stdout);
}
int main(int argc,char **argv)
{
    if(argc!=7)return 2;
    int direct=!strcmp(argv[1],"direct"),raw=atoi(argv[2]),chunk=atoi(argv[3]),seekable=atoi(argv[4]),limit=atoi(argv[5]);fault=argv[6];
    uint8_t n[4];if(fread(n,1,4,stdin)!=4)return 2;int size=AV_RB32(n);
    uint8_t *media=av_mallocz(size+AVPROBE_PADDING_SIZE);if(!media||fread(media,1,size,stdin)!=(size_t)size)return 2;
    if(!strcmp(argv[1],"probe")){
        const FFInputFormat *format=ffifmt(av_find_input_format("shn"));
        AVProbeData data={.filename="input.bin",.buf=media,.buf_size=size};
        fprintf(stderr,"PROBE %d\n",format->read_probe(&data));av_free(media);return 0;
    }
    Memory m={.data=media,.size=size,.chunk=chunk,.seekable=seekable};
    AVIOContext *io=avio_alloc_context(av_malloc(73),73,0,&m,read_mem,NULL,seekable?seek_mem:NULL);
    AVFormatContext *s=avformat_alloc_context();AVPacket *pkt=av_packet_alloc(),*held=av_packet_alloc();
    if(!io||!s||!pkt||!held)return 2;
    av_log_set_level(AV_LOG_QUIET);s->pb=io;s->flags|=AVFMT_FLAG_CUSTOM_IO|AVFMT_FLAG_NOPARSE|AVFMT_FLAG_NOFILLIN;
    const AVInputFormat *fmt=av_find_input_format("shn");AVDictionary *options=NULL;
    if(raw!=-1)av_dict_set_int(&options,"raw_packet_size",raw,0);
    active=1;step=-1;int ret=avformat_open_input(&s,NULL,fmt,&options);av_dict_free(&options);
    fprintf(stderr,"OPEN %d %d %d %d\n",ret,s?(int)s->nb_streams:0,streams_new,streams_free);
    if(ret<0)goto close;
    AVStream *st=s->streams[0];fprintf(stderr,"INFO %d %d %d %"PRId64" %d %d %d\n",st->codecpar->codec_type,st->codecpar->codec_id,ffstream(st)->need_parsing,st->start_time,st->time_base.num,st->time_base.den,fmt->flags);
    for(step=0;step<limit;step++){
        if(step==1 && (fail("time_seek")||fail("byte_seek"))){
            int rr=av_seek_frame(s,0,537,fail("byte_seek")?AVSEEK_FLAG_BYTE:AVSEEK_FLAG_BACKWARD);
            fprintf(stderr,"SEEK %d %d %d\n",rr,m.pos,m.seeks);
        }
        ret=direct?ffifmt(fmt)->read_packet(s,pkt):av_read_frame(s,pkt);
        fprintf(stderr,"CALL %d %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d\n",step,ret,pkt->size,!!pkt->buf,pkt->stream_index,pkt->pos,pkt->pts,pkt->dts,pkt->duration,packets_new,packets_free);
        if(ret>=0 && pkt->size){emit(pkt);if(!held->buf && av_packet_ref(held,pkt)<0)return 2;}
        av_packet_unref(pkt);if(ret<0)break;
    }
close:
    avformat_close_input(&s);
    fprintf(stderr,"CLOSE %d %d %d %d %d %d\n",streams_new,streams_free,packets_new,packets_free,m.reads,m.seeks);
    if(held->buf)emit(held);av_packet_free(&held);av_packet_free(&pkt);
    fprintf(stderr,"RELEASE %d %d %d %d\n",streams_new,streams_free,packets_new,packets_free);
    av_freep(&io->buffer);avio_context_free(&io);av_free(media);
    return streams_new!=streams_free || packets_new!=packets_free;
}
