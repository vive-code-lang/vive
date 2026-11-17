/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *source, *whisper, *sink;
} Graph;

static void open_graph(Graph *g, const char *model)
{
    g->graph = avfilter_graph_alloc();
    av_assert0(g->graph);
    g->graph->nb_threads = 1;
    av_assert0(avfilter_graph_create_filter(&g->source, avfilter_get_by_name("abuffer"), "source",
        "time_base=1/16000:sample_rate=16000:sample_fmt=flt:channel_layout=mono", NULL, g->graph) >= 0);
    g->whisper = avfilter_graph_alloc_filter(g->graph, avfilter_get_by_name("whisper"), "transcriber");
    av_assert0(g->whisper && av_opt_set(g->whisper->priv, "model", model, 0) >= 0);
    av_assert0(av_opt_set_int(g->whisper->priv, "use_gpu", 0, 0) >= 0);
    av_assert0(av_opt_set(g->whisper->priv, "language", "en", 0) >= 0);
    av_assert0(avfilter_init_str(g->whisper, NULL) >= 0);
    av_assert0(avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("abuffersink"), "sink",
                                          NULL, NULL, g->graph) >= 0);
    av_assert0(avfilter_link(g->source, 0, g->whisper, 0) >= 0 && avfilter_link(g->whisper, 0, g->sink, 0) >= 0);
    av_assert0(avfilter_graph_config(g->graph, NULL) >= 0);
}

static void main_error(const char *model)
{
    Graph g = {0};
    AVFrame *f = av_frame_alloc();
    int status;
    int64_t stamp;
    open_graph(&g, model);
    ff_avfilter_link_set_in_status(g.source->outputs[0], AVERROR(EIO), 147);
    av_assert0(av_buffersink_get_frame(g.sink, f) == AVERROR(EIO));
    ff_inlink_acknowledge_status(g.sink->inputs[0], &status, &stamp);
    av_assert0(status == AVERROR(EIO) && stamp == 147);
    puts("upstream EIO delivered at PTS 147");
    av_frame_free(&f);
    avfilter_graph_free(&g.graph);
}

static void retry_last_frame(const char *model)
{
    Graph g = {0};
    AVFrame *frame = av_frame_alloc();
    open_graph(&g, model);
    frame->nb_samples = 16000;
    frame->sample_rate = 16000;
    frame->format = AV_SAMPLE_FMT_FLT;
    frame->pts = 300;
    av_channel_layout_default(&frame->ch_layout, 1);
    av_assert0(av_frame_get_buffer(frame, 0) >= 0);
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples, 1, frame->format);
    av_assert0(av_buffersrc_add_frame(g.source, frame) >= 0 && av_buffersink_get_frame(g.sink, frame) >= 0);
    av_assert0(frame->nb_samples == 16000 && frame->pts == 300);
    av_frame_unref(frame);
    ff_avfilter_link_set_in_status(g.source->outputs[0], AVERROR_EOF, 16300);
    av_max_alloc(1);
    int rc = ff_filter_activate(g.whisper);
    av_max_alloc(INT_MAX);
    av_assert0(rc == AVERROR(ENOMEM));
    av_assert0(ff_filter_activate(g.whisper) == 0);
    av_assert0(av_buffersink_get_frame(g.sink, frame) >= 0 && frame->nb_samples == 1 && frame->pts == 16300);
    av_assert0(((float *)frame->data[0])[0] == 0.f);
    av_frame_unref(frame);
    av_assert0(av_buffersink_get_frame(g.sink, frame) == AVERROR_EOF);
    puts("last-frame allocation retry preserved the queued audio and PTS 16300");
    av_frame_free(&frame);
    avfilter_graph_free(&g.graph);
}

int main(int argc, char **argv)
{
    av_assert0(argc == 2);
    av_log_set_level(AV_LOG_ERROR);
    main_error(argv[1]);
    retry_last_frame(argv[1]);
    return 0;
}
