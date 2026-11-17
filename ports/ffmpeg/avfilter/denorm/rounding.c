/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/intfloat.h"

static int row(enum AVSampleFormat fmt, const char *type)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    char args[128], option[80];
    int ret = -1;
    if (!g || !in || !out)
        goto done;
    g->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_rate=48000:time_base=1/48000:sample_fmt=%s:channel_layout=mono",
             av_get_sample_fmt_name(fmt));
    snprintf(option, sizeof(option), "level=-112.3:type=%s", type);
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), NULL, args, NULL, g) < 0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name("adenorm"), NULL, option, NULL, g) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, g) < 0 ||
        avfilter_link(source, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 ||
        avfilter_graph_config(g, NULL) < 0)
        goto done;
    in->sample_rate = 48000;
    in->format = fmt;
    in->nb_samples = 521;
    in->pts = 17;
    av_channel_layout_default(&in->ch_layout, 1);
    if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata, "clip", "held", 0) < 0)
        goto done;
    for (int i = 0; i < in->nb_samples; i++) {
        if (fmt == AV_SAMPLE_FMT_FLTP) {
            static const uint32_t bits[] = { 0, 0x80000000, 1, 0x34fffffd, 0x7f800011, 0xffc00019 };
            memcpy(in->data[0] + 4*i, &bits[i % 6], 4);
        } else {
            static const uint64_t bits[] = { 0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x3e9aaaaaaaaaaaab),
                                               UINT64_C(0x7ff0000000000011), UINT64_C(0xfff8000000000019) };
            memcpy(in->data[0] + 8*i, &bits[i % 6], 8);
        }
    }
    if (av_buffersrc_write_frame(source, in) < 0 || av_buffersink_get_frame(sink, out) < 0)
        goto done;
    const AVDictionaryEntry *value = av_dict_get(out->metadata, "clip", NULL, 0);
    if (!value || strcmp(value->value, "held") || in->data[0] == out->data[0] ||
        out->pts != in->pts || out->nb_samples != in->nb_samples)
        goto done;
    size_t bytes = out->nb_samples * av_get_bytes_per_sample(fmt);
    ret = fwrite(out->data[0], 1, bytes, stdout) == bytes ? 0 : -1;
    done:
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&g);
    return ret;
}

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    static const char *types[] = { "dc", "ac", "square", "pulse" };
    for (int m = 0; m < 4; m++) {
        if (fesetround(modes[m]))
            return 1;
        for (int type = 0; type < 4; type++)
            if (row(AV_SAMPLE_FMT_FLTP, types[type]) || row(AV_SAMPLE_FMT_DBLP, types[type]))
                return 1;
    }
    return 0;
}
