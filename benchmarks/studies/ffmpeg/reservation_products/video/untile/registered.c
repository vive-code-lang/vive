/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Measure the real registered Untile AVFilterGraph with one reusable video frame. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <valgrind/callgrind.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/imgutils.h"

typedef struct Graph {
    AVFilterGraph *graph;
    AVFilterContext *source, *sink;
    AVFrame *input, *out;
    int grid;
} Graph;
static void require(int ok) { if (!ok) exit(3); }

static void setup(Graph *g, const char *fmt, int w, int h, int grid)
{
    AVFilterContext *filter;
    char opt[180];
    g->graph=avfilter_graph_alloc();
    g->graph->nb_threads=1;
    g->grid=grid;
    av_log_set_level(AV_LOG_QUIET);
    snprintf(opt,sizeof opt,"video_size=%dx%d:pix_fmt=%s:time_base=1/25:frame_rate=25/1:pixel_aspect=1/1",w,h,fmt);
    require(avfilter_graph_create_filter(&g->source,avfilter_get_by_name("buffer"),"source",opt,NULL,g->graph)>=0);
    snprintf(opt,sizeof opt,"%dx%d",grid,grid);
    require(avfilter_graph_create_filter(&filter,avfilter_get_by_name("untile"),"untile",opt,NULL,g->graph)>=0);
    require(avfilter_graph_create_filter(&g->sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g->graph)>=0);
    require(avfilter_link(g->source,0,filter,0)>=0 && avfilter_link(filter,0,g->sink,0)>=0 && avfilter_graph_config(g->graph,NULL)>=0);
    g->out=av_frame_alloc();
    g->input=av_frame_alloc();g->input->width=w;g->input->height=h;g->input->format=av_get_pix_fmt(fmt);
    require(av_frame_get_buffer(g->input,32)>=0);
    const ptrdiff_t unit[4]={1,1,1,1};
    size_t rows[4];
    require(av_image_fill_plane_sizes(rows,g->input->format,h,unit)>=0);
    for(int p=0;p<4;p++)if(g->input->data[p]){
        const int width=av_image_get_linesize(g->input->format,w,p);
        for(size_t y=0;y<rows[p];y++)for(int x=0;x<width;x++)
            g->input->data[p][y*g->input->linesize[p]+x]=(x*7+y*11+p*29)&255;
    }
}
#ifndef VIVE_GRAPH_VERIFY
#define VIVE_GRAPH_VERIFY 0
#endif

static int advance(Graph *g,int n,int inspect)
{
    g->input->pts=n;
    require(av_buffersrc_add_frame_flags(g->source,g->input,AV_BUFFERSRC_FLAG_KEEP_REF)>=0);
    int bytes=0;
    for(int i=0;i<g->grid*g->grid;i++){
        av_frame_unref(g->out);
        require(av_buffersink_get_frame(g->sink,g->out)>=0);
        if(inspect){
            AVFrame *out=g->out;
            require(out->width==g->input->width/g->grid && out->height==g->input->height/g->grid);
            require(out->pts==(int64_t)n*g->grid*g->grid+i && out->buf[0]->data==g->input->buf[0]->data);
            const ptrdiff_t unit[4]={1,1,1,1};
            size_t rows[4];
            require(av_image_fill_plane_sizes(rows,out->format,out->height,unit)>=0);
            for(int p=0;p<4;p++)if(out->data[p]){
                int width=av_image_get_linesize(out->format,out->width,p);
                const uint8_t *expected=g->input->data[p]+(i/g->grid)*rows[p]*g->input->linesize[p]+(i%g->grid)*width;
                require(out->data[p]==expected && out->linesize[p]==g->input->linesize[p]);
                for(size_t y=0;y<rows[p];y++){
                    require(!memcmp(out->data[p]+y*out->linesize[p],expected+y*g->input->linesize[p],width));
                    bytes+=width;
                }
            }
        }
    }
    return bytes;
}
static int64_t ns(clockid_t clock){
    struct timespec t;
    require(clock_gettime(clock,&t)==0);
    return (int64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv)
{
    if(argc!=6)return 2;
    int frames=atoi(argv[5]),warm=6, grid=atoi(argv[4]);
    Graph g={0};setup(&g,argv[1],atoi(argv[2]),atoi(argv[3]),grid);
    for(int i=0;i<warm;i++)advance(&g,i,i==warm-1);
    int64_t wall=ns(CLOCK_MONOTONIC),cpu=ns(CLOCK_THREAD_CPUTIME_ID);
    CALLGRIND_ZERO_STATS;
    CALLGRIND_TOGGLE_COLLECT;
    for(int i=0;i<frames;i++)advance(&g,warm+i,VIVE_GRAPH_VERIFY);
    CALLGRIND_TOGGLE_COLLECT;
    cpu=ns(CLOCK_THREAD_CPUTIME_ID)-cpu;
    wall=ns(CLOCK_MONOTONIC)-wall;
    int bytes=advance(&g,warm+frames,1);
    printf("%d %d %d %" PRId64 " %" PRId64 "\n",frames,frames*grid*grid,bytes,cpu,wall);
    avfilter_graph_free(&g.graph);av_frame_free(&g.out);av_frame_free(&g.input);
    return 0;
}
