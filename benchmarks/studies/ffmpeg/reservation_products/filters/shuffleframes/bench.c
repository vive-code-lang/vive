/* Time the registered AVFilterGraph after all format and option negotiation. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <valgrind/callgrind.h>
#ifdef VIVE_FILTER_PROOF
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
static int observe_output;
static void raster(AVFrame *frame, int write_output, int tag);
#endif
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"

enum { MAX_GROUP=32 };
typedef struct Graph {
    AVFilterGraph *graph;
    AVFilterContext *source,*sink;
    AVFrame *inputs[MAX_GROUP],*out;
    int map[MAX_GROUP],length,outputs;
} Graph;
static void require(int ok) { if(!ok) exit(3); }
static int64_t now(clockid_t c) {
    struct timespec t;require(clock_gettime(c,&t)==0);return t.tv_sec*INT64_C(1000000000)+t.tv_nsec;
}
static void init(Graph *g,const char *fmt,int w,int h,const char *mapping) {
    char options[180],*data=strdup(mapping),*state=NULL;
    for(char *p=strtok_r(data,"|",&state);p;p=strtok_r(NULL,"|",&state)){
        int n=atoi(p);g->map[g->length++]=n;g->outputs+=n>=0;
    }
    free(data);require(g->length>0 && g->length<=MAX_GROUP && g->outputs>0);
    AVFilterContext *shuffle;
    g->graph=avfilter_graph_alloc();g->graph->nb_threads=1;av_log_set_level(AV_LOG_QUIET);
    snprintf(options,sizeof(options),"video_size=%dx%d:pix_fmt=%s:time_base=1/25:frame_rate=25/1:pixel_aspect=1/1",w,h,fmt);
    require(avfilter_graph_create_filter(&g->source,avfilter_get_by_name("buffer"),"src",options,NULL,g->graph)>=0);
    require(avfilter_graph_create_filter(&shuffle,avfilter_get_by_name("shuffleframes"),"frames",mapping,NULL,g->graph)>=0);
    require(avfilter_graph_create_filter(&g->sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g->graph)>=0);
    require(avfilter_link(g->source,0,shuffle,0)>=0 && avfilter_link(shuffle,0,g->sink,0)>=0 && avfilter_graph_config(g->graph,NULL)>=0);
    for(int i=0;i<g->length;i++){
        AVFrame *f=g->inputs[i]=av_frame_alloc();f->width=w;f->height=h;f->format=av_get_pix_fmt(fmt);
        require(av_frame_get_buffer(f,32)>=0);
#ifdef VIVE_FILTER_PROOF
        raster(f,0,i+1);
#endif
        f->opaque=(void *)(uintptr_t)(i+1);
        f->data[0][0]=i+37;
    }
    g->out=av_frame_alloc();
}
static int advance(Graph *g,int group,int inspect){
    int base=group*g->length,seen=0;
    for(int i=0;i<g->length;i++){
        AVFrame *f=g->inputs[i];f->pts=base+i;
        require(av_buffersrc_add_frame_flags(g->source,f,AV_BUFFERSRC_FLAG_KEEP_REF)>=0);
    }
    for(int i=0;i<g->length;i++){
        int wanted=g->map[i];if(wanted<0)continue;
        require(av_buffersink_get_frame(g->sink,g->out)>=0);
        if(inspect){
            require(g->out->pts==base+i && g->out->opaque==g->inputs[wanted]->opaque && g->out->data[0][0]==wanted+37);
            seen++;
        }

#ifdef VIVE_FILTER_PROOF
            if (observe_output) raster(g->out,1,(int)(uintptr_t)g->out->opaque);
#endif
            av_frame_unref(g->out);
    }
    return seen;
}
int main(int argc,char **argv){
    if(argc!=6)return 2;
    int count=atoi(argv[5]);Graph g={0};init(&g,argv[1],atoi(argv[2]),atoi(argv[3]),argv[4]);
    for(int i=0;i<4;i++)require(advance(&g,i,1)==g.outputs);
    int64_t wall=now(CLOCK_MONOTONIC),cpu=now(CLOCK_THREAD_CPUTIME_ID);
#ifdef VIVE_FILTER_PROOF
    observe_output=1;
#endif
    CALLGRIND_ZERO_STATS;CALLGRIND_TOGGLE_COLLECT;
    for(int i=0;i<count;i++)advance(&g,i+4,0);
    CALLGRIND_TOGGLE_COLLECT;
    cpu=now(CLOCK_THREAD_CPUTIME_ID)-cpu;wall=now(CLOCK_MONOTONIC)-wall;
#ifdef VIVE_FILTER_PROOF
    observe_output=0;
#endif
    require(advance(&g,count+4,1)==g.outputs);
#ifndef VIVE_FILTER_PROOF
    printf("%d %d %d %" PRId64 " %" PRId64 "\n",count,g.length*count,g.outputs*count,cpu,wall);
#endif
    avfilter_graph_free(&g.graph);av_frame_free(&g.out);
    for(int i=0;i<g.length;i++)av_frame_free(&g.inputs[i]);
}

#ifdef VIVE_FILTER_PROOF
static void raster(AVFrame *frame, int write_output, int tag)
{
    const AVPixFmtDescriptor *format = av_pix_fmt_desc_get(frame->format);
    if (write_output) {
        fwrite(&frame->pts, sizeof(frame->pts), 1, stdout);
        fwrite(&tag, sizeof(tag), 1, stdout);
    }
    for (int plane = 0; plane < av_pix_fmt_count_planes(frame->format); plane++) {
        int shift = plane == 1 || plane == 2 ? format->log2_chroma_h : 0;
        int height = (frame->height + (1 << shift) - 1) >> shift;
        int width = av_image_get_linesize(frame->format, frame->width, plane);
        for (int y = 0; y < height; y++) {
            uint8_t *row = frame->data[plane] + y * frame->linesize[plane];
            if (write_output) {
                fwrite(row, 1, width, stdout);
            } else {
                for (int x = 0; x < width; x++)
                    row[x] = (uint8_t)(tag * 31 + plane * 19 + x * 7 + y * 13);
            }
        }
    }
}
#endif
