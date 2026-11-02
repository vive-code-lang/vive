/* Compare ordinary requests through FFmpeg's registered, uncached testsrc graph. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavutil/avassert.h"
#include "libavutil/pixfmt.h"

static uint64_t ns(clockid_t id)
{
    struct timespec value;
    av_assert0(!clock_gettime(id, &value));
    return (uint64_t)value.tv_sec * 1000000000 + value.tv_nsec;
}

static AVFilterGraph *open_graph(int width, int height, AVFilterContext **sink)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *format;
    char args[96];
    av_assert0(graph);
    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "size=%dx%d:rate=25:sar=7/5:decimals=2", width, height);
    av_assert0(!avfilter_graph_create_filter(&source, avfilter_get_by_name("testsrc"), "chart", args, NULL, graph));
    av_assert0(!avfilter_graph_create_filter(&format, avfilter_get_by_name("format"), "format", "pix_fmts=rgb24", NULL, graph));
    av_assert0(!avfilter_graph_create_filter(sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, graph));
    av_assert0(!avfilter_link(source, 0, format, 0) && !avfilter_link(format, 0, *sink, 0));
    av_assert0(!avfilter_graph_config(graph, NULL));
    return graph;
}

int main(int argc, char **argv)
{
    av_assert0(argc == 5);
    int width=atoi(argv[1]), height=atoi(argv[2]), frames=atoi(argv[3]);
    int warmup=3, measured=!strcmp(argv[4], "--time");
    FILE *dump=measured ? NULL : fopen(argv[4], "wb");
    av_assert0(frames > 0 && (measured || dump));
    uint64_t cpu=0, wall=0, pixel_sum=0;
    AVFilterContext *sink;
    AVFilterGraph *graph=open_graph(width,height,&sink);
    AVFrame *frame=av_frame_alloc(), *first=av_frame_alloc();
    av_assert0(frame && first);
    for (int i=0; i<warmup+frames; i++) {
        if (measured && i==warmup) {
            cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
            wall=ns(CLOCK_MONOTONIC);
        }
        av_assert0(!av_buffersink_get_frame(sink,frame));
        av_assert0(frame->width==width && frame->height==height && frame->format==AV_PIX_FMT_RGB24);
        av_assert0(frame->pts==i && frame->sample_aspect_ratio.num==7 && frame->sample_aspect_ratio.den==5);
        if (!i)
            av_assert0(!av_frame_ref(first,frame));
        if (dump)
            for (int y=0; y<height; y++)
                av_assert0(fwrite(frame->data[0]+y*frame->linesize[0],3,width,dump)==(size_t)width);
        if (i>=warmup) {
            const int x=(i*137+width/3)%width, y=(i*59+height/2)%height;
            const uint8_t *pixel=frame->data[0]+y*frame->linesize[0]+3*x;
            pixel_sum+=pixel[0]+pixel[1]+pixel[2];
        }
        if (i+1<warmup+frames)
            av_frame_unref(frame);
    }
    if (measured) {
        wall=ns(CLOCK_MONOTONIC)-wall;
        cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    } else {
        av_assert0(!fclose(dump));
    }
    uint8_t held_first=first->data[0][0], held_last=frame->data[0][3*(width-1)];
    av_assert0(first->buf[0]->buffer!=frame->buf[0]->buffer);
    avfilter_graph_free(&graph);
    av_assert0(first->data[0][0]==held_first && frame->data[0][3*(width-1)]==held_last);
    int first_refs=av_buffer_get_ref_count(first->buf[0]),last_refs=av_buffer_get_ref_count(frame->buf[0]);
    av_assert0(first_refs==1 && last_refs==1 && first->pts==0 && frame->pts==warmup+frames-1);
    av_frame_free(&frame);
    av_frame_free(&first);
    printf("{\"width\":%d,\"height\":%d,\"warmup\":%d,\"frames\":%d,\"format\":\"rgb24\","
           "\"cpu_ns\":%" PRIu64 ",\"wall_ns\":%" PRIu64 ",\"pixel_sum\":%" PRIu64 ","
           "\"held_after_graph\":[%d,%d],\"first_last_pts\":[0,%d]}\n",
           width,height,warmup,frames,cpu,wall,pixel_sum,first_refs,last_refs,warmup+frames-1);
}
