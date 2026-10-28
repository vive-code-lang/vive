/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Wrap original AVS3 packets with their physical, independently decoded dimensions. */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
int main(int argc,char **argv)
{
    if (argc!=5) return 2;
    AVFormatContext *in=NULL,*out=NULL;
    if (avformat_open_input(&in,argv[1],av_find_input_format("avs3"),NULL)<0 ||
        avformat_find_stream_info(in,NULL)<0 ||
        avformat_alloc_output_context2(&out,NULL,"matroska",argv[2])<0) return 3;
    AVStream *source=in->streams[0],*st=avformat_new_stream(out,NULL);
    if (!st || source->codecpar->codec_id!=AV_CODEC_ID_AVS3 ||
        avcodec_parameters_copy(st->codecpar,source->codecpar)<0) return 4;
    st->codecpar->width=atoi(argv[3]);st->codecpar->height=atoi(argv[4]);
    st->time_base=source->time_base;st->avg_frame_rate=source->r_frame_rate;
    if (avio_open(&out->pb,argv[2],AVIO_FLAG_WRITE)<0 || avformat_write_header(out,NULL)<0) return 5;
    AVPacket *p=av_packet_alloc();
    int n=0,missing=0,r;
    while ((r=av_read_frame(in,p))>=0) {
        if (p->stream_index!=0) { av_packet_unref(p); continue; }
        if (p->pts==AV_NOPTS_VALUE) { p->pts=p->dts;missing++; }
        av_packet_rescale_ts(p,source->time_base,st->time_base);p->stream_index=0;
        if (av_interleaved_write_frame(out,p)<0) return 6;
        n++;
    }
    if (r!=AVERROR_EOF || av_write_trailer(out)<0 || avio_closep(&out->pb)<0)return 7;
    avformat_free_context(out);avformat_close_input(&in);av_packet_free(&p);
    printf("%d original access units, %d missing presentation times filled from decode time\n",n,missing);
    return n>0 ? 0 : 8;
}
