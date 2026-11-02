/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <time.h>
#include "../copy/frame_fixture.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static int64_t clock_ns(clockid_t kind)
{
    struct timespec ts;av_assert0(!clock_gettime(kind,&ts));
    return INT64_C(1000000000)*ts.tv_sec+ts.tv_nsec;
}

int main(int argc,char **argv)
{
    av_assert0(argc==6);
    int w=atoi(argv[1]),h=atoi(argv[2]),count=atoi(argv[5]);
    enum AVPixelFormat fmt=av_get_pix_fmt(argv[3]);
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(fmt);
    int single=!strcmp(argv[4],"alphaextract"), rgb=!!(d->flags&AV_PIX_FMT_FLAG_RGB);
    int outs=single ? 1 : 4;
    AVFilterGraph *g=avfilter_graph_alloc();av_assert0(g);g->nb_threads=1;
    AVFilterContext *src,*extract,*sinks[4];char args[160];
    snprintf(args,sizeof(args),"video_size=%dx%d:pix_fmt=%d:time_base=1/25:alpha_mode=straight:range=%d",
             w,h,fmt,AVCOL_RANGE_JPEG);
    av_assert0(!avfilter_graph_create_filter(&src,avfilter_get_by_name("buffer"),"src",args,NULL,g));
    av_assert0(!avfilter_graph_create_filter(&extract,avfilter_get_by_name(argv[4]),"e",single ? NULL : rgb ? "r+g+b+a":"y+u+v+a",NULL,g));
    av_assert0(!avfilter_link(src,0,extract,0));
    for(int k=0;k<outs;k++) {
        char name[16];snprintf(name,sizeof(name),"sink%d",k);
        av_assert0(!avfilter_graph_create_filter(&sinks[k],avfilter_get_by_name("buffersink"),name,NULL,NULL,g));
        av_assert0(!avfilter_link(extract,k,sinks[k],0));
    }
    av_assert0(!avfilter_graph_config(g,NULL));
    FixtureCounts owners[4]={0};AVFrame *frames[4],*out=av_frame_alloc();av_assert0(out);
    for(int i=0;i<4;i++) {
        frames[i]=fixture_frame(fmt,w,h,0,i,&owners[i]);frames[i]->alpha_mode=AVALPHA_MODE_STRAIGHT;
    }
    uint64_t checked=0;int64_t cpu=0,wall=0;
    for(int i=0;i<count+4;i++) {
        if(i==4){cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID);wall=clock_ns(CLOCK_MONOTONIC);}
        AVFrame *in=frames[i%4];in->pts=i;
        av_assert0(!av_buffersrc_add_frame_flags(src,in,AV_BUFFERSRC_FLAG_KEEP_REF));
        for(int k=0;k<outs;k++){
            av_assert0(!av_buffersink_get_frame(sinks[k],out));
            if(i<4){
                const AVComponentDescriptor *c=&d->comp[single ? 3 : k];int unit=(c->depth+7)>>3;
                av_assert0(out->pts==i && out->duration==in->duration);
                for(int y=0;y<out->height;y++) for(int x=0;x<out->width;x++) {
                    const uint8_t *p=in->data[c->plane]+(ptrdiff_t)y*in->linesize[c->plane]+c->step*x+c->offset;
                    av_assert0(!memcmp(out->data[0]+(ptrdiff_t)y*out->linesize[0]+unit*x,p,unit));
                    checked+=unit;
                }
            }
            av_frame_unref(out);
        }
    }
    cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=clock_ns(CLOCK_MONOTONIC)-wall;
    av_assert0(!av_buffersrc_close(src,count+4,0));
    for(int k=0;k<outs;k++) av_assert0(av_buffersink_get_frame(sinks[k],out)==AVERROR_EOF);
    avfilter_graph_free(&g);av_frame_free(&out);
    for(int i=0;i<4;i++){av_frame_free(&frames[i]);av_assert0(owners[i].opaque==1);}
    printf("%"PRId64" %"PRId64" %"PRIu64" %d\n",cpu,wall,checked,count);
}
