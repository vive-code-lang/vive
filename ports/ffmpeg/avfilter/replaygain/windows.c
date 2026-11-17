/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#ifndef CONFIG_LIBVIVE_REPLAYGAIN
#define CONFIG_LIBVIVE_REPLAYGAIN 0
#endif
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

/* Inspect accumulated window counts as well as the two readonly AVOptions.
 * Both filter contexts start with their class and this 12,000-bin histogram. */
typedef struct { const AVClass *class; uint32_t bins[12000]; } Windows;

static int observe(int mode, int rate, int large)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    char args[112];
    int ret = 1;
    if (!graph || !in || !out)
        goto done;
    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_rate=%d:time_base=1/%d:sample_fmt=flt:channel_layout=stereo", rate, rate);
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), NULL, args, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name("replaygain"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_link(source, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0)
        goto done;
    Windows *windows = filter->priv;
    if (large) {
        uint32_t first = UINT32_MAX - 24, other = UINT32_C(0x80000031);
#if CONFIG_LIBVIVE_REPLAYGAIN
        AV_WL32(&windows->bins[13], first);
        AV_WL32(&windows->bins[11517], other);
#else
        windows->bins[13] = first;
        windows->bins[11517] = other;
#endif
    }
    for (int step = 0; step < 6; step++) {
        in->format = AV_SAMPLE_FMT_FLT;
        in->sample_rate = rate;
        in->nb_samples = rate / 20;
        in->pts = 213 + (int64_t)step * in->nb_samples;
        av_channel_layout_default(&in->ch_layout, 2);
        if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata, "window", "held", 0) < 0)
            goto done;
        float *samples = (float *)in->data[0];
        for (int i = 0; i < 2 * in->nb_samples; i++) {
            int v = ((1177 * i + 199 * step) % 12843) - 6421;
            samples[i] = step == 2 ? 0.f : v / (float)(5000 + 1800 * step);
        }
        if (av_buffersrc_write_frame(source, in) < 0 || av_buffersink_get_frame(sink, out) < 0 ||
            in->data[0] != out->data[0] || in->nb_samples != out->nb_samples || in->pts != out->pts ||
            !av_dict_get(out->metadata, "window", NULL, 0))
            goto done;
        double peak;
        if (av_opt_get_double(filter->priv, "track_peak", 0, &peak) < 0)
            goto done;
        printf("%d %d %d %d %08x\n", mode, rate, large, step, av_float2int((float)peak));
        av_frame_unref(in);
        av_frame_unref(out);
    }
    if (av_buffersrc_write_frame(source, NULL) < 0 || av_buffersink_get_frame(sink, out) != AVERROR_EOF)
        goto done;
    double gain;
    if (av_opt_get_double(filter->priv, "track_gain", 0, &gain) < 0)
        goto done;
    printf("gain %08x\n", av_float2int((float)gain));
    for (int i = 0; i < 12000; i++) {
#if CONFIG_LIBVIVE_REPLAYGAIN
        uint32_t n = AV_RL32(&windows->bins[i]);
#else
        uint32_t n = windows->bins[i];
#endif
        if (n)
            printf("bin %d %"PRIu32"\n", i, n);
    }
    ret = 0;
done:
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return ret;
}

int main(void)
{
    static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    static const int rates[] = { 8000, 44100, 96000 };
    av_log_set_level(AV_LOG_QUIET);
    for (int m = 0; m < 4; m++) {
        if (fesetround(rounding[m]))
            return 1;
        for (int i = 0; i < 3; i++)
            if (observe(m, rates[i], i == 0))
                return 1;
    }
    return 0;
}
