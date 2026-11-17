/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Exercise a live, negotiated filter while stream clocks change. The CLI
 * ordinarily rebuilds its graph during a rate change and loses this state.
 * A halfway f64 threshold also exercises per-frame f32 conversion as the caller
 * changes its rounding mode. */
#include <fenv.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/filters.h"
#include "libavutil/error.h"
#include "libavutil/opt.h"

extern const FFFilter ff_af_silencedetect;
static int run(int floating)
{
    const int rate[] = { 1000, 2000, 500, 2000 };
    const int size[] = { 2, 3, 7, 13 };
    const int64_t pts[] = { 1000, 1002, 1004, AV_NOPTS_VALUE };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *filter, *sink;
    AVFrame *out = av_frame_alloc();
    int ret;
    graph->nb_threads = 1;
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "source",
                    floating ? "time_base=1/1000:sample_rate=1000:sample_fmt=fltp:channel_layout=stereo"
                             : "time_base=1/1000:sample_rate=1000:sample_fmt=s16p:channel_layout=stereo", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&filter, &ff_af_silencedetect.p, "detect",
                    floating ? "n=1.000000059604644775390625:d=0.001:m=1" : "n=0.25:d=0.005:m=1", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph)) < 0 ||
        (ret = avfilter_link(src, 0, filter, 0)) < 0 || (ret = avfilter_link(filter, 0, sink, 0)) < 0 ||
        (ret = avfilter_graph_config(graph, NULL)) < 0)
        goto done;
    for (int n = 0; n < 4; n++) {
        AVFrame *in = av_frame_alloc();
        AVFilterLink *link = filter->inputs[0], *next = filter->outputs[0];
        if (floating)
            fesetround(n % 2 ? FE_UPWARD : FE_DOWNWARD);
        in->format = floating ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_S16P;
        in->sample_rate = link->sample_rate = next->sample_rate = rate[n];
        in->pts = pts[n];
        in->nb_samples = size[n];
        av_channel_layout_default(&in->ch_layout, 2);
        if ((ret = av_frame_get_buffer(in, 0)) < 0)
            goto done;
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < size[n]; i++)
                if (floating)
                    ((float *)in->extended_data[ch])[i] = 1.0f;
                else
                    ((int16_t *)in->extended_data[ch])[i] = ((n == 1 && ch == 1 && i == 2) || (n == 2 && i == ch)) ? 12000 : 0;
        uint8_t *left = in->extended_data[0];
        if ((ret = filter->input_pads[0].filter_frame(link, in)) < 0 || (ret = av_buffersink_get_frame(sink, out)) < 0)
            goto done;
        if (out->extended_data[0] != left || out->pts != pts[n]) {
            ret = AVERROR_BUG;
            goto done;
        }
        const AVDictionaryEntry *entry = NULL;
        while ((entry = av_dict_iterate(out->metadata, entry)))
            printf("%d %s %s\n", n,entry->key,entry->value);
        av_frame_unref(out);
    }
done:
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    if (ret < 0)
        fprintf(stderr, "%s\n", av_err2str(ret));
    return ret < 0;
}

int main(void)
{
    int saved = fegetround();
    int ret = run(0);
    if (!ret) {
        fesetround(FE_DOWNWARD);
        ret = run(1);
    }
    fesetround(saved);
    return ret;
}
