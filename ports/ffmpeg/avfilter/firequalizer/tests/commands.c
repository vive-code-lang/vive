/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/avassert.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *source, *eq, *sink;
} Graph;

static void open_graph(Graph *g, const char *dump)
{
    g->graph = avfilter_graph_alloc();
    av_assert0(g->graph);
    g->graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(g->graph, AVFILTER_AUTO_CONVERT_NONE);
    av_assert0(avfilter_graph_create_filter(&g->source, avfilter_get_by_name("abuffer"), "source",
        "time_base=1/1000:sample_rate=8000:sample_fmt=fltp:channel_layout=stereo", NULL, g->graph) >= 0);
    g->eq = avfilter_graph_alloc_filter(g->graph, avfilter_get_by_name("firequalizer"), "eq");
    av_assert0(g->eq);
    if (dump) av_assert0(av_opt_set(g->eq->priv, "dumpfile", dump, 0) >= 0);
    av_assert0(avfilter_init_str(g->eq,
        "delay=0.001125:accuracy=125:zero_phase=1:multi=1:scale=linlin:gain_entry=entry(0,1)") >= 0);
    av_assert0(avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("abuffersink"), "out",
        NULL, NULL, g->graph) >= 0);
    av_assert0(avfilter_link(g->source, 0, g->eq, 0) >= 0 && avfilter_link(g->eq, 0, g->sink, 0) >= 0);
    av_assert0(avfilter_graph_config(g->graph, NULL) >= 0);
}

static void command(Graph *g, const char *name, const char *text, int expected)
{
    int rc = avfilter_process_command(g->eq, name, text, NULL, 0, 0);
    printf("%s %s %d\n", name, text, rc);
    av_assert0(rc == expected);
}

static void impulse(Graph *g, int64_t pts, int shared, float gain)
{
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    av_assert0(in && out);
    in->nb_samples = 31;
    in->sample_rate = 8000;
    in->format = AV_SAMPLE_FMT_FLTP;
    in->pts = pts;
    av_channel_layout_default(&in->ch_layout, 2);
    av_assert0(av_frame_get_buffer(in, 0) >= 0);
    av_assert0(av_dict_set(&in->metadata, "frame-origin", "impulse", 0) >= 0);
    for (int ch = 0; ch < 2; ch++)
        for (int i = 0; i < 31; i++)
            ((float *)in->data[ch])[i] = i == 2 ? 0.75f * (ch + 1) : 0.f;
    AVFrame *held = shared ? av_frame_clone(in) : NULL;
    av_assert0(shared ? held && !av_frame_is_writable(in) : av_frame_is_writable(in));
    av_assert0(av_buffersrc_add_frame(g->source, in) >= 0 && av_buffersink_get_frame(g->sink, out) >= 0);
    av_assert0(out->nb_samples == 31 && out->format == AV_SAMPLE_FMT_FLTP);
    av_assert0(out->pts == (pts == AV_NOPTS_VALUE ? pts : pts - 1));
    av_assert0(av_dict_get(out->metadata, "frame-origin", NULL, 0));
    printf("frame %" PRId64 " shared=%d", out->pts, shared);
    for (int ch = 0; ch < 2; ch++) {
        float amplitude = 0.75f * (ch + 1);
        for (int i = 0; i < 31; i++) {
            float actual = ((float *)out->data[ch])[i];
            av_assert0(fabsf(actual - (i == 11 ? amplitude * gain : 0.f)) < 3e-6f);
            if (held) av_assert0(((float *)held->data[ch])[i] == (i == 2 ? amplitude : 0.f));
            printf(" %a", actual);
        }
    }
    putchar('\n');
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
}

static void finish(Graph *g, int64_t pts)
{
    AVFrame *out = av_frame_alloc();
    av_assert0(out && av_buffersrc_close(g->source, pts, 0) >= 0);
    av_assert0(av_buffersink_get_frame(g->sink, out) >= 0 && out->nb_samples == 18);
    av_assert0(out->pts == (pts == AV_NOPTS_VALUE ? pts : pts - 1));
    printf("tail %" PRId64 " %d\n", out->pts, out->nb_samples);
    for (int ch = 0; ch < 2; ch++)
        for (int i = 0; i < out->nb_samples; i++)
            av_assert0(fabsf(((float *)out->data[ch])[i]) < 3e-6f);
    av_frame_unref(out);
    av_assert0(av_buffersink_get_frame(g->sink, out) == AVERROR_EOF);
    av_assert0(av_buffersink_get_frame(g->sink, out) == AVERROR_EOF);
    av_frame_free(&out);
    avfilter_graph_free(&g->graph);
}

int main(int argc, char **argv)
{
    Graph g = {0};
    av_log_set_level(AV_LOG_ERROR);
    if (argc == 3) {
        open_graph(&g, argv[1]);
        command(&g, "gain", "if(ch,0/0,3)", AVERROR(EINVAL));
        av_assert0(rename(argv[1], argv[2]) == 0);
        command(&g, "gain", "0.25", 0);
        avfilter_graph_free(&g.graph);
        return ferror(stdout) != 0;
    }
    av_assert0(argc == 1);
    open_graph(&g, NULL);
    impulse(&g, 0, 0, 1);
    command(&g, "gain_entry", "entry(0,0.5)", 0);
    command(&g, "gain_entry", "entry(1,0.1);entry(1,2)", AVERROR(EINVAL));
    impulse(&g, 91, 1, 0.5f);
    av_max_alloc(1);
    command(&g, "gain_entry", "entry(0,0.5)", 0);
    command(&g, "gain", "0.75", AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    impulse(&g, AV_NOPTS_VALUE, 0, 0.5f);
    command(&g, "gain", "0.75", 0);
    command(&g, "gain_entry", "entry(0,2)", 0);
    impulse(&g, 132, 1, 0.75f);
    command(&g, "gain", "gain_interpolate(f)", 0);
    command(&g, "gain", "if(ch,0/0,3)", AVERROR(EINVAL));
    command(&g, "delay", "0", AVERROR(ENOSYS));
    impulse(&g, 201, 0, 2);
    finish(&g, 205);
    open_graph(&g, NULL);
    impulse(&g, AV_NOPTS_VALUE, 1, 1);
    finish(&g, AV_NOPTS_VALUE);
    return ferror(stdout) != 0;
}
