#ifdef VIVE_FILTER_PROOF
#include "frame_proof.h"
#endif
/* A configured single-thread graph receives real, shared gray frames. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/dict.h"

static uint64_t ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc, char **argv)
{
    if (argc!=6) return 2;
    int w=atoi(argv[1]),h=atoi(argv[2]),amount=atoi(argv[3]),threshold=atoi(argv[4]),loops=atoi(argv[5]);
    char fmt[160],opts[80];
    snprintf(fmt,sizeof(fmt),"video_size=%dx%d:pix_fmt=gray:time_base=1/25:pixel_aspect=1/1",w,h);
    snprintf(opts,sizeof(opts),"amount=%d:threshold=%d",amount,threshold);
    AVFilterGraph *g=avfilter_graph_alloc();AVFilterContext *a,*f,*b;
    g->nb_threads=1;av_log_set_level(AV_LOG_ERROR);
    if (avfilter_graph_create_filter(&a,avfilter_get_by_name("buffer"),"src",fmt,NULL,g)<0 ||
        avfilter_graph_create_filter(&f,avfilter_get_by_name("blackframe"),"black",opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&b,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g)<0 ||
        avfilter_link(a,0,f,0)<0 || avfilter_link(f,0,b,0)<0 || avfilter_graph_config(g,NULL)<0) return 3;
    AVFrame *in=av_frame_alloc(),*out=av_frame_alloc();in->width=w;in->height=h;in->format=AV_PIX_FMT_GRAY8;
    if (av_frame_get_buffer(in,0)<0) return 4;
    for (int y=0;y<h;y++) for (int x=0;x<w;x++) in->data[0][y*in->linesize[0]+x]=(x*71+y*13)&255;
    for (int round=0;round<5;round++) {
        uint64_t begin=ns(),tally=0;
        for (int i=0;i<loops;i++) {
            in->pts=round*loops+i;
            if (av_buffersrc_add_frame_flags(a,in,AV_BUFFERSRC_FLAG_KEEP_REF)<0 || av_buffersink_get_frame(b,out)<0) return 5;
            const AVDictionaryEntry *e=av_dict_get(out->metadata,"lavfi.blackframe.pblack",NULL,0);
            tally+=out->pts+out->data[0][w-1]+(e?strtoull(e->value,NULL,10):0);
#ifdef VIVE_FILTER_PROOF
            write_frame(out);
#endif
            av_frame_unref(out);
        }
#ifndef VIVE_FILTER_PROOF
        printf("%"PRIu64" %"PRIu64"\n",ns()-begin,tally);
#endif
    }
    av_frame_free(&in);av_frame_free(&out);avfilter_graph_free(&g);return 0;
}
