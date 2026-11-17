/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HELD_AUDIO_TEST_H
#define VIVE_FFMPEG_HELD_AUDIO_TEST_H
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

/* Hold the original mono frame to exercise each real filter's separate
 * output path. Emit only its samples so callers can compare host rounding. */
static int held_audio_row(const char *name, const char *options, enum AVSampleFormat fmt,
                          int rate, const void *pattern, int period, int count)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    char args[128];
    int ret = -1;
    if (!graph || !in || !out)
        goto done;
    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_rate=%d:time_base=1/%d:sample_fmt=%s:channel_layout=mono",
             rate, rate, av_get_sample_fmt_name(fmt));
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), NULL, args, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), NULL, options, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_link(source, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0)
        goto done;
    in->sample_rate = rate;
    in->format = fmt;
    in->nb_samples = count;
    in->pts = 17;
    av_channel_layout_default(&in->ch_layout, 1);
    if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata, "clip", "held", 0) < 0)
        goto done;
    int width = av_get_bytes_per_sample(fmt);
    for (int i = 0; i < count; i++)
        memcpy(in->data[0] + i * width, (const uint8_t *)pattern + (i % period) * width, width);
    if (av_buffersrc_write_frame(source, in) < 0 || av_buffersink_get_frame(sink, out) < 0)
        goto done;
    const AVDictionaryEntry *metadata = av_dict_get(out->metadata, "clip", NULL, 0);
    if (!metadata || strcmp(metadata->value, "held") || in->data[0] == out->data[0] ||
        out->pts != in->pts || out->nb_samples != in->nb_samples)
        goto done;
    size_t bytes = count * width;
    ret = fwrite(out->data[0], 1, bytes, stdout) == bytes ? 0 : -1;
    done:
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&graph);
    return ret;
}
#endif
