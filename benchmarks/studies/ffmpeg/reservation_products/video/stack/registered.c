/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Measure the registered FFmpeg graph on already allocated source frames. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include <valgrind/callgrind.h>

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *source[2], *sink;
    AVFrame *tile[2], *out;
    int planes, vertical;
} Graph;

static void checked(int rc)
{
    if (rc < 0) {
        char message[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(rc, message, sizeof message);
        fprintf(stderr, "FFmpeg returned %d (%s)\n", rc, message);
        exit(1);
    }
}

static int rows(const AVFrame *frame, int p)
{
    return frame->format == AV_PIX_FMT_YUV420P && p ? (frame->height + 1)/2 : frame->height;
}

static void prepare(Graph *g, const char *name, const char *format, int width, int height)
{
    AVFilterContext *stack;
    char args[160];
    enum AVPixelFormat fmt = av_get_pix_fmt(format);
    g->graph = avfilter_graph_alloc();
    g->graph->nb_threads = 1;
    g->vertical = !strcmp(name, "vstack");
    g->planes = av_pix_fmt_count_planes(fmt);
    g->out = av_frame_alloc();
    checked(avfilter_graph_create_filter(&stack, avfilter_get_by_name(name), "stack",
            !strcmp(name, "xstack") ? "inputs=2:layout=0_0|w0_0" : "inputs=2", NULL, g->graph));
    for (int i = 0; i < 2; i++) {
        snprintf(args, sizeof args, "video_size=%dx%d:pix_fmt=%s:time_base=1/25:frame_rate=25/1:pixel_aspect=1/1", width, height, format);
        checked(avfilter_graph_create_filter(&g->source[i], avfilter_get_by_name("buffer"),
                i ? "right" : "left", args, NULL, g->graph));
        checked(avfilter_link(g->source[i], 0, stack, i));
        AVFrame *f = g->tile[i] = av_frame_alloc();
        f->format = fmt;
        f->width = width;
        f->height = height;
        f->sample_aspect_ratio = (AVRational){1,1};
        checked(av_frame_get_buffer(f, 32));
        for (int p = 0; p < g->planes; p++) {
            int bytes = av_image_get_linesize(fmt, width, p);
            for (int y=0; y<rows(f,p); y++)
                for (int x=0; x<bytes; x++)
                    f->data[p][y*f->linesize[p]+x] = (uint8_t)(17*i+53*p+5*y+7*x);
        }
    }
    checked(avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, g->graph));
    checked(avfilter_link(stack, 0, g->sink, 0));
    checked(avfilter_graph_config(g->graph, NULL));
}

static void advance(Graph *g, int n)
{
    av_frame_unref(g->out);
    for (int i=0; i<2; i++) {
        g->tile[i]->pts = n;
        checked(av_buffersrc_add_frame_flags(g->source[i], g->tile[i], AV_BUFFERSRC_FLAG_KEEP_REF));
    }
    checked(av_buffersink_get_frame(g->sink, g->out));
}

static int content(const Graph *g, int last)
{
    const AVFrame *f = g->out, *tile=g->tile[0];
    if (f->pts != last || f->format != tile->format ||
        f->width != tile->width * (g->vertical ? 1 : 2) ||
        f->height != tile->height * (g->vertical ? 2 : 1)) exit(2);
    int total=0;
    for (int i=0; i<2; i++) {
        const AVFrame *src=g->tile[i];
        for (int p=0; p<g->planes; p++) {
            int bytes=av_image_get_linesize(src->format,src->width,p);
            int h=rows(src,p);
            for (int y=0; y<h; y++) {
                const uint8_t *out=f->data[p]+(y+(g->vertical ? i*h : 0))*f->linesize[p]+(g->vertical ? 0 : i*bytes);
                if (memcmp(out,src->data[p]+y*src->linesize[p],bytes)) exit(3);
                total+=bytes;
            }
        }
    }
    return total;
}

static int64_t nanoseconds(clockid_t id)
{
    struct timespec t;
    if (clock_gettime(id,&t)) exit(4);
    return (int64_t)t.tv_sec*1000000000+t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc!=6) return 2;
    Graph g={0};
    int frames=atoi(argv[5]), warm=6;
    prepare(&g,argv[1],argv[2],atoi(argv[3]),atoi(argv[4]));
    for (int n=0; n<warm; n++) advance(&g,n);
    content(&g,warm-1);
    const int64_t wall0=nanoseconds(CLOCK_MONOTONIC), cpu0=nanoseconds(CLOCK_THREAD_CPUTIME_ID);
    CALLGRIND_ZERO_STATS;
    CALLGRIND_TOGGLE_COLLECT;
    for (int n=warm; n<warm+frames; n++) {
        advance(&g,n);
#ifdef VIVE_GRAPH_VERIFY
        content(&g,n);
#endif
    }
    CALLGRIND_TOGGLE_COLLECT;
    const int64_t cpu=nanoseconds(CLOCK_THREAD_CPUTIME_ID)-cpu0, wall=nanoseconds(CLOCK_MONOTONIC)-wall0;
    int bytes=content(&g,warm+frames-1);
    printf("%d %d %" PRId64 " %" PRId64 "\n",frames,bytes,cpu,wall);
    avfilter_graph_free(&g.graph);
    av_frame_free(&g.tile[0]);
    av_frame_free(&g.tile[1]);
    av_frame_free(&g.out);
    return 0;
}
