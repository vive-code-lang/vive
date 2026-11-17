/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/intreadwrite.h"

int main(int argc,char **argv)
{
    if(argc!=2) return 2;
    av_log_set_level(AV_LOG_QUIET);
    const AVInputFormat *base = av_find_input_format("rka");
    const FFInputFormat *format = (const FFInputFormat*)base;
    unsigned probes=0;
    for(unsigned i=0;i<1536;i++){
        uint8_t bytes[24+AVPROBE_PADDING_SIZE]={0};
        memcpy(bytes,i%5 ? "RKA7":"RKAX",4);
        AV_WL32(bytes+4,i%7?i*43:0);AV_WL32(bytes+8,i%9?44100:i);
        bytes[12]=i%4;bytes[13]=(i%5==0?7:i%5==1?8:i%5==2?16:24);bytes[15]=i&15;
        AVProbeData p={.filename="",.buf=bytes,.buf_size=16};
        int n=format->read_probe(&p);
        printf("probe %d\n",n);probes++;
    }
    AVFormatContext *s=NULL;
    if(avformat_open_input(&s,argv[1],base,NULL)<0)return 3;
    AVStream *st=s->streams[0];
    const int entries=avformat_index_get_entries_count(st);
    printf("layout %d %d %d %d %"PRId64" %d\n",st->codecpar->sample_rate,st->codecpar->ch_layout.nb_channels,
            st->codecpar->bits_per_raw_sample,st->time_base.den,st->duration,entries);
    AVPacket *pkt=av_packet_alloc();
    for(int i=0;i<entries;i++){
        const AVIndexEntry *e=avformat_index_get_entry(st,i);
        printf("entry %d %"PRId64" %"PRId64" %d\n",i,e->pos,e->timestamp,e->size);
        for(unsigned flags=0;flags<=AVSEEK_FLAG_ANY;flags++)for(int delta=-1;delta<=1;delta++){
            int rc=format->read_seek(s,0,e->timestamp+delta,flags);
            int got=format->read_packet(s,pkt);
            printf("seek %d %d %d %d %d %"PRId64" %"PRId64" ",i,delta,flags,rc,got,pkt->dts,pkt->duration);
            for(int k=0;k<16 && k<pkt->size;k++)printf("%02x",pkt->data[k]);
            putchar('\n');av_packet_unref(pkt);
        }
    }
    int rc=format->read_seek(s,0,INT64_MAX,AVSEEK_FLAG_BACKWARD);
    for(int i=0;i<3;i++){int n=format->read_packet(s,pkt);printf("drain %d %d %d\n",rc,n,pkt->size);av_packet_unref(pkt);}
    av_packet_free(&pkt);avformat_close_input(&s);
    fprintf(stderr,"%u probe scores, %d indexed packet ranges\n",probes,entries);
    return 0;
}
