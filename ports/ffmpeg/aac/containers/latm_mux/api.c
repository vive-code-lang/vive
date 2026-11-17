/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"

typedef struct Sink { int calls, refuse; } Sink;

static void diagnostic(void *opaque,int level,const char *fmt,va_list ap)
{
    if (level <= AV_LOG_ERROR) vfprintf(stderr,fmt,ap);
}

static void show(const uint8_t *p,size_t n)
{
    for (size_t i=0;i<n;++i) printf("%02x",p[i]);
}

static int write_bytes(void *opaque,const uint8_t *p,int n)
{
    Sink *sink=opaque;
    int fail=++sink->calls==sink->refuse;
    printf("W %d %d ",n,fail);
    if (!fail) show(p,n);
    puts("");
    return fail ? AVERROR(EIO) : n;
}

static uint8_t *hex(const char *s,int *n)
{
    *n=!strcmp(s,"-") ? 0 : strlen(s)/2;
    uint8_t *p=av_mallocz(*n+AV_INPUT_BUFFER_PADDING_SIZE);
    for (int i=0;i<*n;++i) {
        unsigned int v;
        if (sscanf(s+i*2,"%2x",&v)!=1) exit(2);
        p[i]=v;
    }
    return p;
}

int main(void)
{
    AVFormatContext *s=NULL;
    AVStream *st=NULL;
    Sink sink={0};
    char *line=NULL;
    size_t cap=0;
    int header=-1,raw=0;
    av_log_set_callback(diagnostic);
    while (getline(&line,&cap,stdin)>=0) {
        char *verb=strtok(line," \n");
        if (!strcmp(verb,"I")) {
            const char *codec=strtok(NULL," \n"),*config=strtok(NULL," \n");
            int interval=atoi(strtok(NULL," \n")),direct=atoi(strtok(NULL," \n"));
            sink.refuse=atoi(strtok(NULL," \n"));
            raw=atoi(strtok(NULL," \n"));
            if (avformat_alloc_output_context2(&s,NULL,"latm",NULL)<0) return 2;
            st=avformat_new_stream(s,NULL);
            st->time_base=(AVRational){1,48000};
            AVCodecParameters *par=st->codecpar;
            par->codec_type=AVMEDIA_TYPE_AUDIO;
            par->codec_id=!strcmp(codec,"aac") ? AV_CODEC_ID_AAC : !strcmp(codec,"loas") ? AV_CODEC_ID_AAC_LATM :
                          !strcmp(codec,"als") ? AV_CODEC_ID_MP4ALS : AV_CODEC_ID_AC3;
            par->sample_rate=48000;
            av_channel_layout_default(&par->ch_layout,2);
            if (strcmp(config,"-")) par->extradata=hex(config,&par->extradata_size);
            s->pb=avio_alloc_context(av_malloc(31),31,1,&sink,NULL,write_bytes,NULL);
            s->pb->direct=direct;
            s->flags|=AVFMT_FLAG_CUSTOM_IO;
            AVDictionary *opts=NULL;
            if (interval!=-1) av_dict_set_int(&opts,"smc-interval",interval,0);
            header=avformat_write_header(s,&opts);
            av_dict_free(&opts);
            printf("I %d\n",header);
        } else if (!strcmp(verb,"P")) {
            const char *payload=strtok(NULL," \n"),*config=strtok(NULL," \n");
            int deny=atoi(strtok(NULL," \n"));
            if (header<0) continue;
            AVPacket *p=av_packet_alloc();
            int n,m;
            uint8_t *data=hex(payload,&n);
            if (av_packet_from_data(p,data,n)<0) return 2;
            if (strcmp(config,"-")) {
                uint8_t *extra=hex(config,&m);
                if (av_packet_add_side_data(p,AV_PKT_DATA_NEW_EXTRADATA,extra,m)<0) return 2;
            }
            if (deny) av_max_alloc(1);
            int ret=raw ? ffofmt(s->oformat)->write_packet(s,p) : av_write_frame(s,p);
            if (deny) av_max_alloc(INT_MAX);
            av_packet_free(&p);
            printf("P %d io=%d config=",ret,s->pb->error);
            show(st->codecpar->extradata,st->codecpar->extradata_size);
            puts("");
        } else if (!strcmp(verb,"T")) {
            int ret=header<0 ? header : av_write_trailer(s);
            avio_flush(s->pb);
            printf("T %d io=%d writes=%d\n",ret,s->pb->error,sink.calls);
            av_freep(&s->pb->buffer);
            avio_context_free(&s->pb);
            avformat_free_context(s);
            sink=(Sink){0};
        } else return 2;
    }
    free(line);
    return 0;
}
