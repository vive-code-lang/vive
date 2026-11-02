#include <valgrind/callgrind.h>
/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/stereo3d.h"
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct Sink { FILE *file; const char *fault; int tail,calls,shorts,errors,seeks; } Sink;
static int write_out(void *opaque,const uint8_t *src,int n)
{
    Sink *s=opaque;
    if(s->tail){
        s->calls++;
        if(!strcmp(s->fault,"enospc")&&!s->errors++)return AVERROR(ENOSPC);
        if(!strcmp(s->fault,"short")&&!s->shorts&&n){s->shorts++;n--;}
    }
    return fwrite(src,1,n,s->file)==n?n:AVERROR(EIO);
}
static int64_t seek_out(void *opaque,int64_t off,int whence)
{
    Sink *s=opaque;
    if(whence==AVSEEK_SIZE){off_t old=ftello(s->file);fseeko(s->file,0,SEEK_END);off_t size=ftello(s->file);fseeko(s->file,old,SEEK_SET);return size;}
    if(s->tail&&!strcmp(s->fault,"seek-fail")&&!s->seeks++)return AVERROR(ESPIPE);
    return fseeko(s->file,off,whence)<0?AVERROR(errno):ftello(s->file);
}
int main(int argc,char **argv)
{
    if(argc!=9)return 1;
    AVFormatContext *in=NULL,*out=NULL;
    if(avformat_open_input(&in,argv[1],NULL,NULL)<0||avformat_find_stream_info(in,NULL)<0)return 2;
    int index=av_find_best_stream(in,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);
    if(index<0||avformat_alloc_output_context2(&out,NULL,argv[5],NULL)<0)return 3;
    AVStream *src=in->streams[index],*dst=avformat_new_stream(out,NULL);
    if(!dst||avcodec_parameters_copy(dst->codecpar,src->codecpar)<0)return 4;
    dst->codecpar->codec_tag=0;dst->time_base=src->time_base;
    AVCodecParameters *par=dst->codecpar;
    if(!strcmp(argv[6],"absent")) {
        av_packet_side_data_remove(par->coded_side_data,&par->nb_coded_side_data,AV_PKT_DATA_STEREO3D);
    } else if(strcmp(argv[6],"preserve")) {
        const AVPacketSideData *sd=av_packet_side_data_get(par->coded_side_data,par->nb_coded_side_data,AV_PKT_DATA_STEREO3D);
        if(!sd) return 5;
        AVStereo3D *s=(AVStereo3D *)sd->data;
        if(sscanf(argv[6],"%d/%d",&s->horizontal_field_of_view.num,&s->horizontal_field_of_view.den)!=2)return 6;
    }
    out->strict_std_compliance=strtol(argv[8],NULL,10);
    Sink s={.file=fopen(argv[2],"w+b"),.fault=argv[3]};
    AVIOContext *io=avio_alloc_context(av_malloc(79),79,1,&s,NULL,write_out,seek_out);
    if(!io||!s.file)return 7;
    out->pb=io;out->flags|=AVFMT_FLAG_CUSTOM_IO;
    if (atoi(argv[7]))out->flags|=AVFMT_FLAG_BITEXACT;
    int rc=avformat_write_header(out,NULL);if(rc<0)return 8;
    AVPacket *pkt=av_packet_alloc(),*hold=av_packet_alloc();int count=0;
    while(count<16&&av_read_frame(in,pkt)>=0){
        if(pkt->stream_index==index){
            if(!count&&av_packet_ref(hold,pkt)<0)return 9;
            av_packet_rescale_ts(pkt,src->time_base,dst->time_base);pkt->stream_index=0;pkt->pos=-1;
            if(av_interleaved_write_frame(out,pkt)<0)return 10;
            count++;
        }
        av_packet_unref(pkt);
    }
    s.tail=1;CALLGRIND_START_INSTRUMENTATION;
rc=av_write_trailer(out);avio_flush(io);
CALLGRIND_STOP_INSTRUMENTATION;int sticky=io->error;
    av_packet_free(&pkt);avformat_close_input(&in);avformat_free_context(out);
    av_freep(&io->buffer);avio_context_free(&io);fclose(s.file);
    if(!hold->buf)return 11;
    FILE *f=fopen(argv[4],"wb");if(!f||fwrite(hold->data,1,hold->size,f)!=(size_t)hold->size)return 12;fclose(f);
    printf("packets %d trailer %d avio %d writes %d short %d error %d seek %d retained %d refs %d\n",count,rc,sticky,s.calls,s.shorts,s.errors,s.seeks,hold->size,av_buffer_get_ref_count(hold->buf));
    av_packet_free(&hold);return 0;
}
