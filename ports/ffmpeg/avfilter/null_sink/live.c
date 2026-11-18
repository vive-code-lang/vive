/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"

static void released(void *opaque, uint8_t *data)
{
    (*(int *)opaque)++;
    av_free(data);
}

static void exercise(int audio)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *sink;
    int count = 0;
    av_assert0(graph);
    graph->nb_threads = 1;
    const char *args = audio ? "sample_rate=8000:time_base=1/8000:sample_fmt=s16:channel_layout=mono" :
                               "video_size=16x16:pix_fmt=gray:time_base=1/25:pixel_aspect=1/1";
    av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name(audio ? "abuffer" : "buffer"),
                                            "in", args, NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name(audio ? "anullsink" : "nullsink"),
                                            "sink", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, sink, 0) >= 0 && avfilter_graph_config(graph, NULL) >= 0);
    for (int held = 0; held < 2; held++) {
        AVFrame *in = av_frame_alloc();
        av_assert0(in);
        if (audio) {
            in->format = AV_SAMPLE_FMT_S16;
            in->sample_rate = 8000;
            in->nb_samples = 11;
            av_channel_layout_default(&in->ch_layout, 1);
        } else {
            in->format = AV_PIX_FMT_GRAY8;
            in->width = in->height = 16;
        }
        in->pts = 101 + held;
        av_assert0(av_frame_get_buffer(in, 0) == 0);
        in->opaque_ref = av_buffer_create(av_malloc(1), 1, released, &count, 0);
        av_assert0(in->opaque_ref);
        AVBufferRef *keep = held ? av_buffer_ref(in->opaque_ref) : NULL;
        av_assert0(av_buffersrc_add_frame_flags(source, in, AV_BUFFERSRC_FLAG_PUSH) >= 0);
        av_frame_free(&in);
        av_assert0(count == 1);
        av_buffer_unref(&keep);
    }
    av_assert0(count == 2);
    avfilter_graph_free(&graph);
    av_assert0(count == 2);
    printf("%s: private and shared frame references released once\n", audio ? "anullsink" : "nullsink");
}

int main(void)
{
    exercise(1);
    exercise(0);
}
