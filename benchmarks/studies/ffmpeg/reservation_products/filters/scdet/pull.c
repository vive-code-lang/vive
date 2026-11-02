/* The ten historical scene transitions drive twelve real registered sink pulls. */
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"
#ifdef VIVE_FILTER_PROOF
#include "frame_proof.h"
#endif

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    const int w=atoi(argv[1]), h=atoi(argv[2]), held=atoi(argv[4]), pass=atoi(argv[5]);
    const int fmt=av_get_pix_fmt(argv[3]), planes=av_pix_fmt_count_planes(fmt);
    const AVPixFmtDescriptor *desc=av_pix_fmt_desc_get(fmt);
    const int depth=desc->comp[0].depth, wide=depth>8;
    char spec[160], options[32];
    snprintf(spec,sizeof(spec),"video_size=%dx%d:pix_fmt=%s:time_base=1/25:frame_rate=25/1",w,h,argv[3]);
    snprintf(options,sizeof(options),"t=10:s=%d",pass);
    AVFilterGraph *graph=avfilter_graph_alloc(); graph->nb_threads=1;
    AVFilterContext *src,*detect,*sink;
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("buffer"),"source",spec,NULL,graph)<0 ||
        avfilter_graph_create_filter(&detect,avfilter_get_by_name("scdet"),"scene",options,NULL,graph)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,graph)<0 ||
        avfilter_link(src,0,detect,0)<0 || avfilter_link(detect,0,sink,0)<0 || avfilter_graph_config(graph,NULL)<0) return 3;
    const int pictures[]={0,0,80,80,152,8,8,84,84,0};
    AVFrame *keep[12]={0}; double previous_difference=0;
    for (int i=0;i<12;++i) {
        AVFrame *in=av_frame_alloc(), *out=av_frame_alloc();
        const int value=pictures[i%10]<<(depth-8);
        in->format=fmt; in->width=w; in->height=h; in->pts=i; in->duration=1;
        if (av_frame_get_buffer(in,32)<0) return 4;
        for (int p=0;p<AV_NUM_DATA_POINTERS && in->buf[p];++p) memset(in->buf[p]->data,0,in->buf[p]->size);
        for (int p=0;p<planes;++p) {
            int pw=p?AV_CEIL_RSHIFT(w,desc->log2_chroma_w):w, ph=p?AV_CEIL_RSHIFT(h,desc->log2_chroma_h):h;
            for (int y=0;y<ph;++y) for (int x=0;x<pw;++x) {
                uint8_t *dst=in->data[p]+(ptrdiff_t)y*in->linesize[p]+(wide?2:1)*x;
                if (wide) AV_WN16(dst,value); else *dst=value;
            }
        }
        if (av_buffersrc_add_frame_flags(src,in,0)<0) return 5;
        av_frame_free(&in);
        CALLGRIND_TOGGLE_COLLECT;
        int ret=av_buffersink_get_frame(sink,out);
        CALLGRIND_TOGGLE_COLLECT;
        const double difference=i?fabs(pictures[i%10]-pictures[(i-1)%10])*100.0/256.0:0;
        const double score=fmin(difference,fabs(difference-previous_difference)); previous_difference=difference;
        if (pass && score<10) {
            if (ret!=AVERROR(EAGAIN)) return 6;
            printf("drop=%d\n",i); av_frame_free(&out); continue;
        }
        if (ret<0 || out->pts!=i || out->format!=fmt || out->width!=w || out->height!=h) return 7;
        AVDictionaryEntry *tag=av_dict_get(out->metadata,"lavfi.scd.score",NULL,0), *mafd=av_dict_get(out->metadata,"lavfi.scd.mafd",NULL,0);
        if (!tag || !mafd || fabs(atof(tag->value)-score)>0.000501 || fabs(atof(mafd->value)-difference)>0.000501) return 8;
#ifdef VIVE_FILTER_PROOF
        write_frame(out);
#endif
        printf("frame=%d mafd=%s score=%s\n",i,mafd->value,tag->value);
        if (held) keep[i]=out; else av_frame_free(&out);
    }
    if (av_buffersrc_close(src,12,0)<0) return 9;
    AVFrame *last=av_frame_alloc(); if (av_buffersink_get_frame(sink,last)!=AVERROR_EOF) return 10;
    av_frame_free(&last); avfilter_graph_free(&graph);
    for (int i=0;i<12;++i) av_frame_free(&keep[i]);
    return 0;
}
