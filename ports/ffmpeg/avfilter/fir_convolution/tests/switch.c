/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/filters.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

typedef struct Graph {
    AVFilterGraph *graph;
    int channels, threads;
    AVFilterContext *main, *ir[2], *fir, *sink;
} Graph;

static const char mono[] = "time_base=1/8000:sample_rate=8000:sample_fmt=fltp:channel_layout=mono";

static AVFilterContext *source(AVFilterGraph *g, const char *name, const char *media)
{
    AVFilterContext *s = NULL;
    av_assert0(avfilter_graph_create_filter(&s, avfilter_get_by_name("abuffer"), name, media, NULL, g) >= 0);
    return s;
}

static int wire(Graph *g, const char *options, const char *signal_media, const char *ir_media)
{
    g->graph = avfilter_graph_alloc();
    av_assert0(g->graph);
    g->graph->nb_threads = g->threads ? g->threads : 1;
    avfilter_graph_set_auto_convert(g->graph, AVFILTER_AUTO_CONVERT_NONE);
    g->main = source(g->graph, "signal", signal_media);
    g->ir[0] = source(g->graph, "first", ir_media);
    g->ir[1] = source(g->graph, "second", ir_media);
    av_assert0(avfilter_graph_create_filter(&g->fir, avfilter_get_by_name("afir"), "fir",
                                             options, NULL, g->graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("abuffersink"), "sink",
                                             NULL, NULL, g->graph) >= 0);
    av_assert0(avfilter_link(g->main, 0, g->fir, 0) >= 0);
    av_assert0(avfilter_link(g->ir[0], 0, g->fir, 1) >= 0);
    av_assert0(avfilter_link(g->ir[1], 0, g->fir, 2) >= 0);
    av_assert0(avfilter_link(g->fir, 0, g->sink, 0) >= 0);
    return avfilter_graph_config(g->graph, NULL);
}

static void configure(Graph *g, const char *mode, int quantum)
{
    char options[160];
    const char *signal = g->channels == 5
             ? "time_base=1/8000:sample_rate=8000:sample_fmt=fltp:channel_layout=5.0" : mono;
    snprintf(options, sizeof(options), "nbirs=2:irload=%s:minp=%d:maxp=%d:irfmt=mono:irnorm=-1:precision=float",
             mode, quantum, quantum < 8 ? 8 : quantum);
    av_assert0(wire(g, options, signal, mono) >= 0);
    av_assert0(ff_filter_get_nb_threads(g->fir) == g->graph->nb_threads);
}

static void formats(void)
{
    const char *stereo = "time_base=1/8000:sample_rate=8000:sample_fmt=fltp:channel_layout=stereo";
    const char *other_rate = "time_base=1/16000:sample_rate=16000:sample_fmt=fltp:channel_layout=mono";
    const char *dbl = "time_base=1/8000:sample_rate=8000:sample_fmt=dblp:channel_layout=mono";
    const struct { const char *signal, *ir, *mode; int channels; } cases[] = {
        {stereo, mono, "irfmt=mono", 2}, {stereo, mono, "irfmt=input", 0},
        {mono, other_rate, "irfmt=mono", 0}, {mono, dbl, "precision=auto", 0},
        {dbl, dbl, "precision=float", 0},
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        char options[96];
        Graph g = {0};
        snprintf(options, sizeof(options), "nbirs=2:minp=8:maxp=8:%s", cases[i].mode);
        int rc = wire(&g, options, cases[i].signal, cases[i].ir);
        if (cases[i].channels) {
            av_assert0(rc >= 0 && g.fir->outputs[0]->ch_layout.nb_channels == cases[i].channels &&
                       g.fir->outputs[0]->sample_rate == 8000 && g.fir->outputs[0]->format == AV_SAMPLE_FMT_FLTP);
        } else {
            av_assert0(rc < 0);
        }
        printf("format %zu %d\n", i, rc);
        avfilter_graph_free(&g.graph);
    }
}

static AVFrame *samples(AVFilterContext *source, int pts, int n, float value)
{
    AVFrame *f = av_frame_alloc();
    av_assert0(f);
    f->format = AV_SAMPLE_FMT_FLTP;
    f->sample_rate = 8000;
    f->nb_samples = n;
    f->pts = pts;
    av_assert0(av_channel_layout_copy(&f->ch_layout, &source->outputs[0]->ch_layout) >= 0);
    av_assert0(av_frame_get_buffer(f, 0) >= 0);
    for (int ch = 0; ch < f->ch_layout.nb_channels; ch++)
        for (int i = 0; i < n; i++) ((float *)f->extended_data[ch])[i] = value * (ch + 1);
    return f;
}

static void push(AVFilterContext *src, int pts, int n, float value)
{
    AVFrame *f = samples(src, pts, n, value);
    av_assert0(av_buffersrc_add_frame(src, f) >= 0);
    av_frame_free(&f);
}

static void status(Graph *g, int expected)
{
    AVFrame *f = av_frame_alloc();
    int rc = av_buffersink_get_frame(g->sink, f);
    printf("status %d\n", rc);
    av_assert0(rc == expected);
    av_frame_free(&f);
}

static void receive(Graph *g, int pts, float previous, float next)
{
    AVFrame *f = av_frame_alloc();
    int rc = av_buffersink_get_frame(g->sink, f);
    av_assert0(rc >= 0 && f->pts == pts && f->nb_samples == 8 && f->format == AV_SAMPLE_FMT_FLTP);
    av_assert0(f->ch_layout.nb_channels == (g->channels ? g->channels : 1));
    printf("frame %d", pts);
    for (int ch = 0; ch < f->ch_layout.nb_channels; ch++) {
        for (int i = 0; i < 8; i++) {
            float actual = ((float *)f->extended_data[ch])[i];
            float target = (previous + (next - previous) * (i + 1) / 8.f) * (ch + 1);
            printf(" %a", actual);
            av_assert0(fabsf(actual - target) < 1e-5f);
        }
    }
    putchar('\n');
    av_frame_free(&f);
}

static void command(Graph *g, const char *key, const char *arg, int expected)
{
    int rc = avfilter_process_command(g->fir, key, arg, NULL, 0, 0);
    av_assert0(rc == expected);
    printf("%s %s %d\n", key, arg, rc);
}

static void load_ir(AVFilterContext *src, float value)
{
    push(src, 0, 1, value);
    av_assert0(av_buffersrc_close(src, 1, 0) >= 0);
}

static void step(Graph *g, int *pts, float a, float b)
{
    push(g->main, *pts, 8, 1);
    receive(g, *pts, a, b);
    *pts += 8;
}

static void run(int access, int channels, int threads)
{
    Graph g = { .channels = channels, .threads = threads };
    int pts = 40;
    configure(&g, access ? "access" : "init", 8);
    load_ir(g.ir[0], 1);
    push(g.main, 24, 8, 1);
    if (!access) {
        status(&g, AVERROR(EAGAIN));
        load_ir(g.ir[1], -0.5f);
    }
    receive(&g, 24, 1, 1);
    command(&g, "ir", "1", 0);
    push(g.main, 32, 8, 1);
    if (access) {
        status(&g, AVERROR(EAGAIN));
        /* The delayed bank must accumulate three quanta before fading. */
        push(g.ir[1], 0, 19, 0);
        push(g.ir[1], 19, 1, -0.5f);
        av_assert0(av_buffersrc_close(g.ir[1], 20, 0) >= 0);
    }
    receive(&g, 32, 1, 1);
    if (access) {
        step(&g, &pts, 1, 1);
        step(&g, &pts, 1, 1);
    }
    step(&g, &pts, 1, -0.5f);
    command(&g, "ir", "32", AVERROR(ERANGE));
    step(&g, &pts, -0.5f, -0.5f);
    command(&g, "wet", "0.5", 0);
    step(&g, &pts, -0.25f, -0.25f);
    command(&g, "ir", "0", 0);
    step(&g, &pts, -0.25f, -0.25f);
    step(&g, &pts, -0.25f, 0.5f);
    pts += 91;
    step(&g, &pts, 0.5f, 0.5f);
    av_assert0(av_buffersrc_close(g.main, pts, 0) >= 0);
    status(&g, AVERROR_EOF);
    status(&g, AVERROR_EOF);
    avfilter_graph_free(&g.graph);
}

static void packet(Graph *g, int pts, int n)
{
    AVFrame *f = av_frame_alloc();
    av_assert0(av_buffersink_get_frame(g->sink, f) >= 0 && f->pts == pts && f->nb_samples == n);
    printf("packet %d %d\n", pts, n);
    av_frame_free(&f);
}

static void packetization(int prequeue)
{
    Graph g = {0};
    configure(&g, "access", 2);
    load_ir(g.ir[0], 1);
    push(g.main, 23, 11, 1);
    if (!prequeue) packet(&g, 23, 10);
    push(g.main, 34, 11, 1);
    if (prequeue) packet(&g, 23, 22);
    else packet(&g, 33, 12);
    push(g.main, 45, 1, 1);
    av_assert0(av_buffersrc_close(g.main, 46, 0) >= 0);
    packet(&g, 45, 1);
    status(&g, AVERROR_EOF);
    avfilter_graph_free(&g.graph);
}

static void timeline(void)
{
    Graph g = {0};
    const float previous[] = {0, 0, 0, 1, 1, 0};
    const float next[] =     {0, 0, 1, 1, 0, 0};
    configure(&g, "init:enable='not(between(t,0.002,0.0039))'", 8);
    load_ir(g.ir[0], 0);
    load_ir(g.ir[1], 1);
    for (int i = 0; i < 6; i++) {
        push(g.main, i * 8, 8, 1);
        receive(&g, i * 8, previous[i], next[i]);
    }
    av_assert0(av_buffersrc_close(g.main, 48, 0) >= 0);
    status(&g, AVERROR_EOF);
    avfilter_graph_free(&g.graph);
}

static void allocation_failure(void)
{
    Graph g = {0};
    configure(&g, "init", 8);
    load_ir(g.ir[0], 1);
    load_ir(g.ir[1], 1);
    int pts = 0;
    step(&g, &pts, 1, 1); /* All IR storage is already committed. */

    AVFrame *in = samples(g.main, pts, 8, 1);
    AVBufferRef *held = av_buffer_ref(in->buf[0]);
    av_assert0(held && av_buffersrc_add_frame(g.main, in) >= 0);
    av_frame_free(&in);
    av_max_alloc(1);
    int rc = ff_filter_activate(g.fir);
    av_max_alloc(INT_MAX);
    av_assert0(rc == AVERROR(ENOMEM) && av_buffer_get_ref_count(held) == 1);
    printf("output allocation %d, input released\n", rc);
    av_buffer_unref(&held);
    pts += 8;
    step(&g, &pts, 1, 1);
    avfilter_graph_free(&g.graph);
}

static void downstream_stop(void)
{
    Graph g = {0};
    configure(&g, "access", 8);
    ff_inlink_set_status(g.sink->inputs[0], AVERROR_EOF);
    av_assert0(ff_filter_activate(g.fir) == 0);
    av_assert0(av_buffersrc_get_status(g.main) && av_buffersrc_get_status(g.ir[0]) &&
               av_buffersrc_get_status(g.ir[1]));
    puts("downstream EOF closed all three inputs");
    avfilter_graph_free(&g.graph);
}

static void switch_tail(int warmed)
{
    const int quantum = 8192, tail = 37;
    Graph g = {0};
    configure(&g, "init", quantum);
    load_ir(g.ir[0], 1);
    load_ir(g.ir[1], -0.5f);
    for (int block = 0; block <= 1 + warmed; block++) {
        AVFrame *out = av_frame_alloc();
        int last = block == 1 + warmed;
        int pts = block * quantum, n = last ? tail : quantum;
        if (block == 1) command(&g, "ir", "1", 0);
        push(g.main, pts, n, 1);
        if (last) av_assert0(av_buffersrc_close(g.main, pts + n, 0) >= 0);
        av_assert0(av_buffersink_get_frame(g.sink, out) >= 0 && out->pts == pts && out->nb_samples == n);
        for (int i = 0; i < n; i++) {
            float expected = last && warmed ? 1.f - 1.5f * (i + 1) / quantum : 1.f;
            av_assert0(fabsf(((float *)out->extended_data[0])[i] - expected) < 1e-5f);
        }
        av_frame_free(&out);
    }
    status(&g, AVERROR_EOF);
    printf("short final IR-switch block, warmup=%d\n", warmed);
    avfilter_graph_free(&g.graph);
}

static void padded_input(void)
{
    Graph g = {0};
    configure(&g, "access:dry=0.5", 8);
    push(g.ir[0], 0, 8, 1);
    av_assert0(av_buffersrc_close(g.ir[0], 8, 0) >= 0);
    AVFrame *in = samples(g.main, 0, 8, 1e18f), *out = av_frame_alloc();
    const float input[] = {1, -2, 3}, expected[] = {0.5f, -0.5f, 1};
    memcpy(in->data[0], input, sizeof(input));
    in->nb_samples = 3;
    av_assert0(av_buffersrc_add_frame(g.main, in) >= 0 && av_buffersrc_close(g.main, 3, 0) >= 0);
    av_assert0(av_buffersink_get_frame(g.sink, out) >= 0 && out->nb_samples == 3);
    for (int i = 0; i < 3; i++)
        av_assert0(fabsf(((float *)out->data[0])[i] - expected[i]) < 1e-5f);
    puts("dry scaling ignores bytes beyond the final input sample");
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&g.graph);
}

static void terminal_ir(int end, int expected)
{
    Graph g = {0};
    configure(&g, "access", 8);
    if (end == AVERROR_EOF)
        av_assert0(av_buffersrc_close(g.ir[0], 0, 0) >= 0);
    else
        ff_avfilter_link_set_in_status(g.ir[0]->outputs[0], end, 0);
    push(g.main, 0, 8, 1);
    /* Drive one activation: an empty IR has no samples that a later pull can consume. */
    int rc = ff_filter_activate(g.fir);
    av_assert0(rc == expected);
    printf("terminal IR %d -> %d\n", end, rc);
    avfilter_graph_free(&g.graph);
}

static void main_error(void)
{
    Graph g = {0};
    configure(&g, "access", 8);
    load_ir(g.ir[0], 1);
    int pts = 0;
    step(&g, &pts, 1, 1);
    ff_avfilter_link_set_in_status(g.main->outputs[0], AVERROR(EIO), 147);
    status(&g, AVERROR(EIO));
    int code;
    int64_t timestamp;
    ff_inlink_acknowledge_status(g.sink->inputs[0], &code, &timestamp);
    av_assert0(code == AVERROR(EIO) && timestamp == 147);
    avfilter_graph_free(&g.graph);
}

static void retry_partial_segment(int cap)
{
    Graph g = {0};
    configure(&g, "access", 8);
    AVFrame *ir = samples(g.ir[0], 0, 311, 0);
    ((float *)ir->extended_data[0])[0] = 1;
    av_assert0(av_buffersrc_add_frame(g.ir[0], ir) >= 0);
    av_frame_free(&ir);
    av_assert0(av_buffersrc_close(g.ir[0], 311, 0) >= 0);
    push(g.main, 0, 8, 1);

    av_max_alloc(cap);
    int rc = ff_filter_activate(g.fir);
    av_max_alloc(INT_MAX);
    av_assert0(rc == AVERROR(ENOMEM));
    av_assert0(ff_filter_activate(g.fir) == 0);
    receive(&g, 0, 1, 1);
    printf("partial segment allocation %d refused and recovered\n", cap);
    avfilter_graph_free(&g.graph);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_ERROR);
    if (argc == 2 && !strcmp(argv[1], "terminal-ir")) {
        terminal_ir(AVERROR_EOF, AVERROR(EINVAL));
        terminal_ir(AVERROR(EIO), AVERROR(EIO));
        main_error();
        retry_partial_segment(64);
        retry_partial_segment(256);
        return ferror(stdout) != 0;
    }
    if (argc == 2 && !strcmp(argv[1], "switch-tail")) {
        switch_tail(0);
        switch_tail(1);
        padded_input();
        return ferror(stdout) != 0;
    }
    if (argc == 2 && (!strcmp(argv[1], "five-serial") || !strcmp(argv[1], "five-parallel"))) {
        run(1, 5, !strcmp(argv[1], "five-serial") ? 1 : 3);
        return ferror(stdout) != 0;
    }
    av_assert0(argc == 1);
    formats();
    packetization(0);
    packetization(1);
    run(0, 1, 1);
    run(1, 1, 1);
    timeline();
    allocation_failure();
    downstream_stop();
    return ferror(stdout) != 0;
}
