/* Time real AVFormat allocation/open/read/close with the same resident input. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/file.h"
#include "libavutil/mem.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "avio_reader.h"

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc, char **argv) {
    if(argc!=6&&argc!=7)return 2;
    const int capture=argc==7;
    const int loops=atoi(argv[2]),seekable=atoi(argv[3]),chunk=atoi(argv[4]),route=atoi(argv[5]);
    const AVInputFormat *gif=av_find_input_format("gif");
    uint8_t *data;size_t n;
    av_log_set_level(AV_LOG_QUIET);
    if(av_file_map(argv[1],&data,&n,0,NULL)<0)return 4;
    uint64_t sum=0,bytes=0,packets=0,reads=0,seeks=0;
    uint64_t t=now();
    for(int k=0;k<loops;k++) {
        Reader rd={data,n,0,-1,chunk,0,0};
        AVIOContext *pb=avio_alloc_context(av_malloc(32768),32768,0,&rd,get,NULL,seekable?seek_cb:NULL);
        AVFormatContext *s=avformat_alloc_context();s->pb=pb;s->flags|=AVFMT_FLAG_CUSTOM_IO;
        if(avformat_open_input(&s,"benchmark.gif",gif,NULL)<0)return 5;
        AVStream *st=s->streams[0];
        if(capture){ int64_t metadata[]={st->duration,st->nb_frames,st->codecpar->width,st->codecpar->height};fwrite(metadata,sizeof(metadata),1,stdout); }
        sum+=st->duration+st->nb_frames+st->codecpar->width+st->codecpar->height;
        if(route) {
            AVPacket *pkt=av_packet_alloc();int ret;
            while((ret=(route==1?ffifmt(gif)->read_packet(s,pkt):av_read_frame(s,pkt)))>=0) {
                if(capture){int64_t metadata[]={pkt->pts,pkt->dts,pkt->duration,pkt->pos,pkt->size,pkt->flags};fwrite(metadata,sizeof(metadata),1,stdout);fwrite(pkt->data,1,pkt->size,stdout);}
                bytes+=pkt->size;sum+=pkt->data[0]+pkt->data[pkt->size-1]+pkt->pos;packets++;av_packet_unref(pkt);
            }
            if(ret!=AVERROR_EOF)return 6;
            av_packet_free(&pkt);
        }
        avformat_close_input(&s);
        av_freep(&pb->buffer);avio_context_free(&pb);
        reads+=rd.reads;seeks+=rd.seeks;
    }
    uint64_t elapsed=now()-t;av_file_unmap(data,n);
    if(!capture)printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",elapsed,sum,bytes,packets,reads,seeks);
    return 0;
}
