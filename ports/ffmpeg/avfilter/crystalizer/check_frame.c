/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static AVFrame *input(enum AVSampleFormat fmt, int samples, int pts)
{
    AVFrame *frame = av_frame_alloc();
    av_assert0(frame);
    frame->format = fmt;
    frame->sample_rate = 48000;
    frame->nb_samples = samples;
    frame->pts = pts;
    frame->duration = samples;
    av_channel_layout_default(&frame->ch_layout, 2);
    av_assert0(av_frame_get_buffer(frame, 0) >= 0);
    av_assert0(av_dict_set(&frame->metadata, "marker", "crystal", 0) >= 0);
    int planar = av_sample_fmt_is_planar(fmt);
    for (int ch = 0; ch < 2; ch++)
        for (int n = 0; n < samples; n++) {
            uint8_t *plane = frame->extended_data[planar ? ch : 0];
            int at = planar ? n : 2 * n + ch;
            double x = ((3 * n + ch) % 9 - 4) * .125;
            if (av_get_bytes_per_sample(fmt) == 4)
                ((float *)plane)[at] = x;
            else
                ((double *)plane)[at] = x;
        }
    return frame;
}

static void exercise(enum AVSampleFormat fmt)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *effect, *sink;
    AVFrame *out = av_frame_alloc();
    const char *name = av_get_sample_fmt_name(fmt);
    char opts[96];
    snprintf(opts, sizeof(opts), "sample_rate=48000:time_base=1/48000:sample_fmt=%s:channel_layout=stereo", name);
    av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in", opts, NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&effect, avfilter_get_by_name("crystalizer"), "fx", "i=2:c=0", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, effect, 0) >= 0 && avfilter_link(effect, 0, sink, 0) >= 0);
    av_assert0(avfilter_graph_config(graph, NULL) >= 0);

    for (int kept = 0; kept <= 1; kept++) {
        AVFrame *in = input(fmt, 11, 71 + 11 * kept);
        uint8_t *original = in->data[0];
        AVBufferRef *held = kept ? av_buffer_ref(in->buf[0]) : NULL;
        int64_t pts = in->pts;
        av_assert0(av_buffersrc_add_frame(source, in) >= 0);
        av_frame_free(&in);
        av_assert0(av_buffersink_get_frame(sink, out) >= 0);
        av_assert0((out->data[0] == original) == !kept);
        av_assert0(out->pts == pts && out->nb_samples == 11 && out->duration == 11);
        av_assert0(!strcmp(av_dict_get(out->metadata, "marker", NULL, 0)->value, "crystal"));
        if (held) {
            double first = av_get_bytes_per_sample(fmt) == 4 ? *(float *)original : *(double *)original;
            av_assert0(first == -.5);
        }
        av_frame_unref(out);
        av_buffer_unref(&held);
    }
    AVFrame *in = input(fmt, 12000, 199);
    AVBufferRef *held = av_buffer_ref(in->buf[0]);
    av_assert0(av_buffersrc_add_frame(source, in) >= 0);
    av_frame_free(&in);
    av_max_alloc(16384);
    int status = av_buffersink_get_frame(sink, out);
    av_max_alloc(SIZE_MAX);
    av_assert0(status == AVERROR(ENOMEM));
    av_buffer_unref(&held);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    printf("%s: writable input reused, shared input retained, allocation refused\n", name);
}

int main(void)
{
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_FLTP,
                                            AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_DBLP };
    for (unsigned i = 0; i < sizeof(formats) / sizeof(*formats); ++i)
        exercise(formats[i]);
}
