#define _POSIX_C_SOURCE 200809L
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/samplefmt.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t ns(void)
{
    struct timespec stamp;
    clock_gettime(CLOCK_MONOTONIC_RAW, &stamp);
    return (uint64_t)stamp.tv_sec * 1000000000 + stamp.tv_nsec;
}
int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    const int fmt = av_get_sample_fmt(argv[1]), n = atoi(argv[2]), delay = atoi(argv[3]);
    const int bytes = av_get_bytes_per_sample(fmt), blocks = 11, iterations = 64;
    AVFilterGraph *graph = avfilter_graph_alloc();
    graph->nb_threads = 1;
    AVFilterContext *src, *effect, *sink;
    char config[128];
    snprintf(config, sizeof(config), "sample_fmt=%s:sample_rate=48000:time_base=1/48000:channel_layout=stereo", argv[1]);
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src", config, NULL, graph) < 0) return 3;
    snprintf(config, sizeof(config), "delays=0S|%dS", delay);
    if (avfilter_graph_create_filter(&effect, avfilter_get_by_name("adelay"), "effect", config, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(src, 0, effect, 0) < 0 || avfilter_link(effect, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0) return 4;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    uint64_t sum = 0, elapsed = 0;
    for (int i = 0; i < blocks * iterations; i++) {
        in->format = fmt;
        in->sample_rate = 48000;
        in->nb_samples = n;
        in->pts = (int64_t)i * n;
        av_channel_layout_default(&in->ch_layout, 2);
        if (av_frame_get_buffer(in, 0) < 0) return 5;
        for (int c = 0; c < 2; c++) {
            uint8_t *samples = in->extended_data[c];
            for (int k = 0; k < n * bytes; k++) samples[k] = (31 * k + 13 * i + 97 * c) & 255;
        }
        if (av_buffersrc_add_frame_flags(src, in, 0) < 0) return 6;
        uint64_t start = ns();
        int ret = av_buffersink_get_frame(sink, out);
        elapsed += ns() - start;
        if (ret < 0 || out->nb_samples != n) return 7;
        for (int c = 0; c < 2; c++)
            for (int k = 0; k < n * bytes; k++) sum += out->extended_data[c][k];
        av_frame_unref(out);
        if ((i + 1) % iterations == 0) {
            printf("%"PRIu64" %"PRIu64"\n", elapsed, sum);
            elapsed = 0;
        }
    }
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return 0;
}
