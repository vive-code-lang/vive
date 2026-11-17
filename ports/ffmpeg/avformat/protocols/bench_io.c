/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavformat/avformat.h"
#include "libavformat/url.h"

typedef struct Source { uint8_t bytes[65536]; unsigned pos,max; } Source;
static uint64_t tick(clockid_t id)
{
    struct timespec t;clock_gettime(id,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static int deliver(void *opaque,uint8_t *out,int n)
{
    Source *s=opaque;
    if (n>(int)s->max)n=s->max;
    if (n==1)*out=s->bytes[s->pos];
    else {
        unsigned first=65536-s->pos;if(first>(unsigned)n)first=n;
        memcpy(out,s->bytes+s->pos,first);memcpy(out+first,s->bytes,n-first);
    }
    s->pos=(s->pos+n)&65535;return n;
}
static int url_read(URLContext *h,uint8_t *out,int n) {return deliver(h->priv_data,out,n);}
static const URLProtocol source_proto={.name="memory",.url_read=url_read};
static uint64_t read_packets(const char *filename)
{
    AVFormatContext *f=NULL;AVPacket *pkt=av_packet_alloc();uint64_t sum=0;
    int r=avformat_open_input(&f,filename,NULL,NULL);
    if (r<0)exit(11);
    while((r=av_read_frame(f,pkt))>=0){
        sum+=pkt->size+(pkt->size?pkt->data[pkt->size-1]:0);
        av_packet_unref(pkt);
    }
    if(r!=AVERROR_EOF)exit(12);
    av_packet_free(&pkt);avformat_close_input(&f);
    return sum;
}
int main(int argc,char **argv)
{
    if (argc<3)return 2;
    av_log_set_level(AV_LOG_QUIET);
    const char *op=argv[1];int n=atoi(argv[2]);uint64_t sum=0;
    static Source s;for(int i=0;i<65536;i++)s.bytes[i]=(i*39+i/256)&255;
    uint8_t out[4096];URLContext h={.prot=&source_proto,.flags=1,.priv_data=&s};
    AVIOContext *io=NULL;s.max=65536;
    if (!strcmp(op,"avio-byte")||!strcmp(op,"avio-bulk")){
        io=avio_alloc_context(av_malloc(32768),32768,0,&s,deliver,NULL,NULL);
        if(!io)return 3;
    }
    uint64_t w=tick(CLOCK_MONOTONIC),c=tick(CLOCK_PROCESS_CPUTIME_ID);
    if(!strcmp(op,"lookup")){
        static const char *const urls[]={"file:/tmp/x","plain/name","tcp://host:9","https://host/media",
            "subfile,,start,1,end,9,,:file:x","cache:pipe:0","crypto+file:x","unregistered://x"};
        for(int i=0;i<n;i++){const char *r=avio_find_protocol_name(urls[i&7]);sum+=r?(uint8_t)r[0]:0;}
    }else if(!strcmp(op,"url-byte")){
        for(int i=0;i<n;i++){if(ffurl_read2(&h,out,1)!=1)return 4;sum+=out[0];}
    }else if(!strcmp(op,"url-fragment")){
        s.max=3;
        for(int i=0;i<n;i++){if(ffurl_read_complete(&h,out,17)!=17)return 4;sum+=out[16];}
    }else if(!strcmp(op,"url-bulk")||!strcmp(op,"avio-bulk")){
        for(int i=0;i<n;i++){
            int r=io?avio_read(io,out,sizeof(out)):ffurl_read_complete(&h,out,sizeof(out));
            if(r!=sizeof(out))return 4;sum+=out[sizeof(out)-1];
        }
    }else if(!strcmp(op,"avio-byte")){
        for(int i=0;i<n;i++)sum+=avio_r8(io);
    }else if(!strcmp(op,"media")){
        for(int i=0;i<n;i++)sum+=read_packets(argv[3]);
    }else return 3;
    c=tick(CLOCK_PROCESS_CPUTIME_ID)-c;w=tick(CLOCK_MONOTONIC)-w;
    if(io){av_freep(&io->buffer);avio_context_free(&io);}
    printf("%s %"PRIu64" %"PRIu64" %"PRIu64"\n",op,sum,w,c);return 0;
}
