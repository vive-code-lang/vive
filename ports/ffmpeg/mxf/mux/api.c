/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static AVStream *copy_stream(AVFormatContext *dst,const AVStream *src)
{
    AVStream *st=avformat_new_stream(dst,NULL);
    if (!st || avcodec_parameters_copy(st->codecpar,src->codecpar)<0) exit(2);
    st->codecpar->codec_tag=0; st->time_base=src->time_base;
    st->avg_frame_rate=src->avg_frame_rate; st->r_frame_rate=src->r_frame_rate;
    return st;
}

static void observe(const char *input,int test,FILE *record)
{
    AVFormatContext *in=NULL,*out=NULL;
    AVPacket *pkt=av_packet_alloc();
    AVStream *v=NULL,*a=NULL;
    const int atom=(test==6 || test==7 || test==10 || test==23);
    const int d10=(test==8 || test==9 || test==11);
    const int audio_only=(test==6 || test==7 || test==23);
    uint8_t *bytes=NULL;
    int vi,ai,header,packet=0,trailer=0,packets=0;
    av_log_set_level(AV_LOG_QUIET);
    if (avformat_open_input(&in,input,NULL,NULL)<0 || avformat_find_stream_info(in,NULL)<0) exit(2);
    vi=av_find_best_stream(in,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);
    ai=av_find_best_stream(in,AVMEDIA_TYPE_AUDIO,-1,-1,NULL,0);
    if (!pkt || vi<0 || ai<0 || avformat_alloc_output_context2(&out,NULL,atom?"mxf_opatom":d10?"mxf_d10":"mxf",NULL)<0 ||
        avio_open_dyn_buf(&out->pb)<0) exit(2);
    out->flags|=AVFMT_FLAG_BITEXACT;
    if (test==4) a=copy_stream(out,in->streams[ai]);
    if (!audio_only) v=copy_stream(out,in->streams[vi]);
    if (!a) a=copy_stream(out,in->streams[ai]);
    if (test==1 || test==2) {
        v->avg_frame_rate=(AVRational){27,1}; v->r_frame_rate=v->avg_frame_rate;
        if (test==2) out->strict_std_compliance=FF_COMPLIANCE_UNOFFICIAL;
    }
    if (test==3) v->codecpar->format=AV_PIX_FMT_NONE;
    if (test==5) a->codecpar->sample_rate=44100;
    if (test==6) { av_channel_layout_uninit(&a->codecpar->ch_layout); av_channel_layout_default(&a->codecpar->ch_layout,2); }
    if (test==7) a->codecpar->codec_id=AV_CODEC_ID_PCM_F32LE;
    if (test==9 || test==11) {
        v->codecpar->codec_id=AV_CODEC_ID_MPEG2VIDEO; v->codecpar->bit_rate=test==11?30000000:33000000;
        if (test==11) copy_stream(out,in->streams[ai]);
    }
    if (test==12 || test==26) {
        AVStream *data=avformat_new_stream(out,NULL); if (!data) exit(2);
        data->codecpar->codec_type=AVMEDIA_TYPE_DATA; data->codecpar->codec_id=AV_CODEC_ID_BIN_DATA;
        data->time_base=(AVRational){1,25};
        if (test==26) av_dict_set(&data->metadata,"data_type","vbi_vanc_smpte_436M",0);
    }
    if (test==13) av_dict_set(&out->metadata,"timecode","invalid",0);
    if (test==14) {
        av_dict_set(&v->metadata,"timecode","10:00:00:01",0);
        av_dict_set(&v->metadata,"file_package_name","stream name",0);
        av_dict_set(&out->metadata,"material_package_name","Unicode 🎬",0);
        av_dict_set(&out->metadata,"reel_name","🎞️",0);
        av_dict_set(&out->metadata,"creation_time","1969-12-31T23:59:59.444000Z",0);
    }
    if (test>=16 && test<=18) {
        size_t chars=32765+test-16;
        char *name=av_malloc(chars+1);
        if (!name) exit(2);
        memset(name,'x',chars);name[chars]=0;
        av_dict_set(&out->metadata,"comment_name",name,AV_DICT_DONT_STRDUP_VAL);
        av_opt_set_int(out->priv_data,"store_user_comments",1,0);
    }
    if (test==19) av_dict_set(&out->metadata,"file_package_name","a\xC0\xAFz\xF0\x9F\x8E\x9E",0);
    if (test==24) v->codecpar->codec_id=AV_CODEC_ID_H264;
    if (test==25) v->codecpar->codec_id=AV_CODEC_ID_VP9;
    if (test==27) av_dict_set(&out->metadata,"creation_time","2000-02-29T23:59:59.996000Z",0);
    header=avformat_write_header(out,NULL);
    if (header>=0) {
        if (test!=15) while (packets<9 && av_read_frame(in,pkt)>=0) {
            int stream=pkt->stream_index;
            AVStream *dst=stream==vi?v:stream==ai?a:NULL;
            if (dst && !(test==20 && stream==vi) && !(test==21 && stream==ai)) {
                pkt->stream_index=dst->index;
                av_packet_rescale_ts(pkt,in->streams[stream]->time_base,dst->time_base);
                if (test==22 && stream==vi && pkt->size>8) { if (av_packet_make_writable(pkt)<0) exit(2); memset(pkt->data,0,pkt->size); }
                packet=(test==20 || test==22 || test==24)?av_write_frame(out,pkt):av_interleaved_write_frame(out,pkt);
                packets++;
            }
            av_packet_unref(pkt);
            if (packet<0) break;
        }
        trailer=av_write_trailer(out);
    }
    int n=avio_close_dyn_buf(out->pb,&bytes); out->pb=NULL;
    fprintf(record,"%d %d %d %d %d %d\n",test,header,packet,trailer,packets,n);
    if (n<0 || (n && fwrite(bytes,1,n,record)!=(size_t)n)) exit(2);
    av_free(bytes); av_packet_free(&pkt); avformat_free_context(out); avformat_close_input(&in);
}

int main(int argc,char **argv)
{
    if (argc!=3) return 2;
    observe(argv[1],atoi(argv[2]),stdout);
    return ferror(stdout);
}
