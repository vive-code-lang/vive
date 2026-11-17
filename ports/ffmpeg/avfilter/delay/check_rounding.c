/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavfilter/buffersink.h>
#include <libavfilter/buffersrc.h>

static void check(int code)
{
    if (code < 0) {
        fprintf(stderr, "adelay: %s\n", av_err2str(code));
        exit(1);
    }
}

static AVFilterContext *filter(AVFilterGraph *graph, const char *name, const char *args)
{
    AVFilterContext *ctx;
    check(avfilter_graph_create_filter(&ctx, avfilter_get_by_name(name), name, args, NULL, graph));
    return ctx;
}

/* Observe the delay from the first nonzero sample in the left plane. */
static int latency(const char *delays, int command)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    graph->nb_threads = 1;
    AVFilterContext *src = filter(graph, "abuffer", "sample_rate=44100:sample_fmt=s16p:"
                                  "channel_layout=stereo:time_base=1/44100");
    AVFilterContext *delay = filter(graph, "adelay", command ? "0S|0S" : delays);
    AVFilterContext *sink = filter(graph, "abuffersink", NULL);
    check(avfilter_link(src, 0, delay, 0));
    check(avfilter_link(delay, 0, sink, 0));
    check(avfilter_graph_config(graph, NULL));
    if (command)
        check(avfilter_process_command(delay, "delays", delays, NULL, 0, 0));

    AVFrame *frame = av_frame_alloc();
    frame->format = AV_SAMPLE_FMT_S16P;
    frame->sample_rate = 44100;
    frame->nb_samples = 8;
    frame->pts = 0;
    av_channel_layout_default(&frame->ch_layout, 2);
    check(av_frame_get_buffer(frame, 0));
    for (int ch = 0; ch < 2; ch++)
        memset(frame->data[ch], 1, frame->nb_samples * sizeof(int16_t));
    check(av_buffersrc_add_frame(src, frame));
    check(av_buffersink_get_frame(sink, frame));
    int pos = 0;
    while (pos < frame->nb_samples && !((int16_t *)frame->data[0])[pos])
        pos++;
    av_frame_free(&frame);
    avfilter_graph_free(&graph);
    return pos;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const char *fractional = "0.022675737|0S";
    unsigned observed = 0;
    for (unsigned i = 0; i < sizeof(modes) / sizeof(*modes); i++) {
        if (fesetround(modes[i]))
            return 1;
        int initial = latency(fractional, 0), updated = latency(fractional, 1);
        if (initial != updated || initial > 1 || latency("2S|0S", 0) != 2 || fegetround() != modes[i])
            return 1;
        observed |= 1u << initial;
        printf("%d\n", initial);
    }
    return observed != 3;
}
