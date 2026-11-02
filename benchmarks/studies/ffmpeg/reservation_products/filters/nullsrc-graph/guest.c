/* Measure actual unpainted AVFilter requests with nonzero bytes supplied by the allocator. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/video.h"
#include "libavutil/avassert.h"
#include "libavutil/imgutils.h"

static AVFilterContext *subject;
static unsigned issued;
static int row_bytes;

static uint8_t mark(unsigned id, unsigned side)
{
    return (uint8_t)(17 * id + 31 + 79 * side);
}

static uint8_t *row_end(AVFrame *frame)
{
    return frame->data[0] + (ptrdiff_t)(frame->height-1)*frame->linesize[0] + row_bytes-1;
}

AVFrame *__real_ff_get_video_buffer(AVFilterLink *, int, int);
AVFrame *__wrap_ff_get_video_buffer(AVFilterLink *link, int width, int height)
{
    AVFrame *frame=__real_ff_get_video_buffer(link,width,height);
    if (frame && link->src==subject) {
        frame->data[0][0]=mark(issued,0);
        *row_end(frame)=mark(issued,1);
        ++issued;
    }
    return frame;
}

int main(int argc, char **argv)
{
    av_assert0(argc==5);
    int width=atoi(argv[1]),height=atoi(argv[2]),frames=atoi(argv[4]),warmup=3;
    const char *format=argv[3]; char args[100];
    AVFilterGraph *graph=avfilter_graph_alloc();AVFilterContext *sink,*layout;
    av_assert0(graph);graph->nb_threads=1;avfilter_graph_set_auto_convert(graph,AVFILTER_AUTO_CONVERT_NONE);
    snprintf(args,sizeof(args),"size=%dx%d:rate=25:sar=7/5",width,height);
    av_assert0(!avfilter_graph_create_filter(&subject,avfilter_get_by_name("nullsrc"),"original",args,NULL,graph));
    av_assert0(!avfilter_graph_create_filter(&layout,avfilter_get_by_name("format"),"layout",format,NULL,graph));
    av_assert0(!avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,graph));
    av_assert0(!avfilter_link(subject,0,layout,0)&&!avfilter_link(layout,0,sink,0)&&!avfilter_graph_config(graph,NULL));
    int fmt=subject->outputs[0]->format;
    row_bytes=av_image_get_linesize(fmt,width,0);av_assert0(row_bytes>0);
    AVFrame *frame=av_frame_alloc(),*first=NULL,*last=NULL;uint64_t sum=0;
    for (int i=0;i<warmup+frames;i++) {
        if (i==warmup) { CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; }
        av_assert0(!av_buffersink_get_frame(sink,frame));
        av_assert0(frame->pts==i && frame->duration==1 && frame->format==fmt);
        av_assert0(frame->data[0][0]==mark(i,0) && *row_end(frame)==mark(i,1));
        if (i>=warmup)sum+=frame->data[0][0]+*row_end(frame);
        if (!i)first=av_frame_clone(frame);
        if (i==warmup+frames-1)last=av_frame_clone(frame);
        av_frame_unref(frame);
    }
    CALLGRIND_STOP_INSTRUMENTATION; CALLGRIND_DUMP_STATS;
    av_assert0(first && last && first->data[0]!=last->data[0] && issued==warmup+frames);
    avfilter_graph_free(&graph);av_frame_free(&frame);
    av_assert0(av_buffer_get_ref_count(first->buf[0])==1 && av_buffer_get_ref_count(last->buf[0])==1);
    av_assert0(first->data[0][0]==mark(0,0) && *row_end(last)==mark(warmup+frames-1,1));
    printf("{\"width\":%d,\"height\":%d,\"format\":\"%s\",\"warmup\":%d,\"measured\":%d,\"issued\":%u,\"sum\":%"PRIu64",\"retained\":[1,1],\"last_pts\":%"PRId64"}\n",
           width,height,format,warmup,frames,issued,sum,last->pts);
    av_frame_free(&first);av_frame_free(&last);
}
