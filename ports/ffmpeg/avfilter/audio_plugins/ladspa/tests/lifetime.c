/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/avassert.h"
#include "libavutil/opt.h"

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *input, *effect, *sink;
    int channels;
} Graph;

static int open_graph(Graph *g, const char *file, const char *plugin, int channels)
{
    char format[100];
    g->channels = channels;
    g->graph = avfilter_graph_alloc();
    av_assert0(g->graph);
    g->graph->nb_threads = 1;
    snprintf(format, sizeof(format), "sample_rate=8000:time_base=1/8000:sample_fmt=fltp:channel_layout=%s",
             channels == 1 ? "mono" : "stereo");
    av_assert0(avfilter_graph_create_filter(&g->input, avfilter_get_by_name("abuffer"),
                                           "input", format, NULL, g->graph) >= 0);
    g->effect = avfilter_graph_alloc_filter(g->graph, avfilter_get_by_name("ladspa"), "processor");
    av_assert0(g->effect && av_opt_set(g->effect, "file", file, AV_OPT_SEARCH_CHILDREN) >= 0);
    av_assert0(av_opt_set(g->effect, "plugin", plugin, AV_OPT_SEARCH_CHILDREN) >= 0);
    av_assert0(avfilter_init_str(g->effect, NULL) >= 0);
    av_assert0(avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("abuffersink"),
                                           "output", NULL, NULL, g->graph) >= 0);
    av_assert0(avfilter_link(g->input, 0, g->effect, 0) >= 0);
    av_assert0(avfilter_link(g->effect, 0, g->sink, 0) >= 0);
    return avfilter_graph_config(g->graph, NULL);
}

static void control(Graph *g, const char *name, const char *value, int expected)
{
    int rc = avfilter_process_command(g->effect, name, value, NULL, 0, 0);
    av_assert0(rc == expected);
    printf("command %s %s %d\n", name, value, rc);
}

static void frame(Graph *g, int pts, int retained, float gain)
{
    AVFrame *f = av_frame_alloc(), *copy = NULL;
    av_assert0(f);
    av_channel_layout_default(&f->ch_layout, g->channels);
    f->sample_rate = 8000; f->format = AV_SAMPLE_FMT_FLTP; f->nb_samples = 5; f->pts = pts;
    av_assert0(av_frame_get_buffer(f, 0) >= 0);
    for (int c = 0; c < g->channels; c++)
        for (int n = 0; n < 5; n++)
            ((float *)f->extended_data[c])[n] = 16 * c + pts + n;
    if (retained) {
        copy = av_frame_clone(f);
        av_assert0(copy);
    }
    av_assert0(av_buffersrc_add_frame(g->input, f) >= 0);
    av_assert0(av_buffersink_get_frame(g->sink, f) >= 0);
    av_assert0(f->format == AV_SAMPLE_FMT_FLTP && f->nb_samples == 5 && f->pts == pts);
    for (int c = 0; c < g->channels; c++)
        for (int n = 0; n < 5; n++) {
            float x = 16 * c + pts + n, y = ((float *)f->extended_data[c])[n];
            av_assert0(y == x * gain);
            if (copy) av_assert0(((float *)copy->extended_data[c])[n] == x);
        }
    printf("frame %d %d %d %.2f\n", pts, g->channels, retained, gain);
    av_frame_free(&copy);
    av_frame_free(&f);
}

int main(int argc, char **argv)
{
    Graph graph;
    unsigned counts[6];
    av_assert0(argc == 2);
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    void (*census)(unsigned *) = library ? dlsym(library, "fixture_counts") : NULL;
    av_assert0(census);
    av_assert0(open_graph(&graph, argv[1], "refuse_second", 2) == AVERROR_EXTERNAL);
    avfilter_graph_free(&graph.graph);
    census(counts);
    av_assert0(counts[0] == 0 && counts[1] == 1 && counts[2] == 1 && counts[3] == 1 && counts[4] == 1);

    av_assert0(open_graph(&graph, argv[1], "refuse_second", 1) == 0);
    frame(&graph, 0, 0, 1);
    avfilter_graph_free(&graph.graph);
    av_assert0(open_graph(&graph, argv[1], "separate", 2) == 0);
    frame(&graph, 0, 0, 1);
    control(&graph, "c0", "2", 0);
    frame(&graph, 5, 1, 2);
    control(&graph, "c0", "0.499", AVERROR(EINVAL));
    control(&graph, "c0", "2.1", AVERROR(EINVAL));
    control(&graph, "c2", "1", AVERROR(EINVAL));
    control(&graph, "bad", "1", AVERROR(EINVAL));
    control(&graph, "c0", "wrong", AVERROR(EINVAL));
    frame(&graph, 10, 0, 2);
    control(&graph, "c0", "0.5", 0);
    frame(&graph, 15, 1, .5f);
    avfilter_graph_free(&graph.graph);
    census(counts);
    av_assert0(counts[0] == 0 && counts[1] == 4 && counts[2] == counts[1] &&
               counts[3] == counts[1] && counts[4] == counts[1] && counts[5] == 0);
    printf("live %u created %u activated %u deactivated %u cleaned %u illegal aliases %u\n",
           counts[0], counts[1], counts[2], counts[3], counts[4], counts[5]);
    dlclose(library);
    return ferror(stdout) != 0;
}
