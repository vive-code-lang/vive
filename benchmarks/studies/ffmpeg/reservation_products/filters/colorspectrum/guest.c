/* Count one original request, then serialize both retained frames after graph destruction. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavutil/pixfmt.h"

static AVFilterContext *add(AVFilterGraph *graph, const char *name, const char *args)
{
    AVFilterContext *filter = NULL;
    av_assert0(avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), name, args, NULL, graph) == 0);
    return filter;
}

int main(int argc, char **argv)
{
    av_assert0(argc == 4);
    int cached = !strcmp(argv[2], "clone");
    av_assert0(cached || !strcmp(argv[2], "draw"));
    AVFilterGraph *graph = avfilter_graph_alloc();
    av_assert0(graph);
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    AVFilterContext *source = add(graph, "colorspectrum", argv[1]);
    AVFilterContext *sink = add(graph, "buffersink", NULL);
    av_assert0(avfilter_link(source, 0, sink, 0) == 0 && avfilter_graph_config(graph, NULL) == 0);
    AVFrame *frames[2] = {av_frame_alloc(), av_frame_alloc()};
    AVFrame *end = av_frame_alloc();
    av_assert0(frames[0] && frames[1] && end);
    if (cached)
        av_assert0(av_buffersink_get_frame(sink, frames[0]) == 0);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    int status = av_buffersink_get_frame(sink, frames[cached]);
    CALLGRIND_STOP_INSTRUMENTATION;
    CALLGRIND_DUMP_STATS;
    av_assert0(status == 0);
    if (!cached)
        av_assert0(av_buffersink_get_frame(sink, frames[1]) == 0);
    av_assert0(av_buffersink_get_frame(sink, end) == AVERROR_EOF);
    av_assert0(frames[0]->buf[0]->data == frames[1]->buf[0]->data);
    int live_refs = av_buffer_get_ref_count(frames[0]->buf[0]);
    avfilter_graph_free(&graph);
    int after_graph = av_buffer_get_ref_count(frames[0]->buf[0]);
    FILE *output = fopen(argv[3], "wb");
    av_assert0(output);
    for (int i = 0; i < 2; ++i) {
        AVFrame *f = frames[i];
        av_assert0(f->pts == i && f->duration == 1 && f->format == AV_PIX_FMT_GBRPF32LE);
        av_assert0(f->sample_aspect_ratio.num == 7 && f->sample_aspect_ratio.den == 5);
        for (int p = 0; p < 3; ++p)
            for (int y = 0; y < f->height; ++y)
                av_assert0(fwrite(f->data[p] + (ptrdiff_t)y * f->linesize[p], 4, f->width, output) == (size_t)f->width);
    }
    av_assert0(fclose(output) == 0);
    av_frame_free(&frames[0]);
    int after_peer = av_buffer_get_ref_count(frames[1]->buf[0]);
    av_assert0(live_refs == 3 && after_graph == 2 && after_peer == 1);
    printf("{\"pts\":[0,1],\"refs\":[%d,%d,%d],\"bytes\":%" PRId64 ",\"selected_pts\":%d}\n",
           live_refs, after_graph, after_peer, (int64_t)frames[1]->width * frames[1]->height * 24, cached);
    av_frame_free(&frames[1]);
    av_frame_free(&end);
    return 0;
}
