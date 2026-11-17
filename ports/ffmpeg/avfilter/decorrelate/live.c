/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

enum { samples = 509 };

static int64_t collect(int64_t seed, int rate, double *output)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *fx, *sink;
    char args[128];
    av_assert0(graph);
    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_rate=%d:time_base=1/%d:sample_fmt=dblp:channel_layout=mono", rate, rate);
    av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), NULL, args, NULL, graph) >= 0);
    snprintf(args, sizeof(args), "stages=9:seed=%"PRId64, seed);
    av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("adecorrelate"), NULL, args, NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(src, 0, fx, 0) >= 0 && avfilter_link(fx, 0, sink, 0) >= 0);
    if (!output)
        av_max_alloc(16384);
    int status = avfilter_graph_config(graph, NULL);
    av_max_alloc(SIZE_MAX);
    if (!output) {
        av_assert0(status == AVERROR(ENOMEM));
        avfilter_graph_free(&graph);
        return 0;
    }
    av_assert0(status == 0 && av_opt_get_int(fx->priv, "seed", 0, &seed) == 0 && seed >= 0 && seed <= UINT32_MAX);
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    av_assert0(in && out);
    in->format = AV_SAMPLE_FMT_DBLP;
    in->sample_rate = rate;
    in->nb_samples = in->duration = samples;
    in->pts = 31;
    av_channel_layout_default(&in->ch_layout, 1);
    av_assert0(av_frame_get_buffer(in, 0) >= 0 && av_dict_set(&in->metadata, "marker", "held", 0) == 0);
    const uint64_t values[] = { 0x3fd5555555555555, 0xbff0000000000001, 1, 0x8000000000000000,
                                0x3fedcba867543210, 0xbfb1092837465abc, 0x0010000000000000 };
    for (int i = 0; i < samples; i++)
        memcpy(in->data[0] + 8 * i, &values[i % 7], 8);
    av_assert0(av_buffersrc_write_frame(src, in) >= 0 && av_buffersink_get_frame(sink, out) >= 0);
    av_assert0(in->data[0] != out->data[0] && out->pts == 31 && out->nb_samples == samples &&
               out->duration == samples && !strcmp(av_dict_get(out->metadata, "marker", NULL, 0)->value, "held"));
    for (int i = 0; i < samples; i++)
        av_assert0(!memcmp(in->data[0] + 8 * i, &values[i % 7], 8));
    memcpy(output, out->data[0], samples * 8);
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&graph);
    return seed;
}

int main(void)
{
    double values[samples], replay[samples];
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    for (int i = 0; i < 4; i++) {
        av_assert0(fesetround(modes[i]) == 0);
        av_assert0(collect(4831961, 44100, values) == 4831961);
        av_assert0(fwrite(values, 8, samples, stdout) == samples);
    }
    av_assert0(fesetround(FE_TONEAREST) == 0);
    int64_t seed = collect(-1, 44100, values);
    av_assert0(collect(seed, 44100, replay) == seed && !memcmp(values, replay, sizeof(values)));
    collect(42, 3000000, NULL);
}
