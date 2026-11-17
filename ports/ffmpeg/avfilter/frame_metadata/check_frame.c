/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static void release(void *opaque, uint8_t *storage)
{
    ++*(int *)opaque;
    av_free(storage);
}

int main(void)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    AVFrame *out = av_frame_alloc();
    int released = 0;
    av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in",
               "sample_rate=8000:time_base=1/8000:sample_fmt=s16:channel_layout=mono", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&filter, avfilter_get_by_name("ametadata"), "select",
               "select:key=key:value=keep", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, filter, 0) >= 0 && avfilter_link(filter, 0, sink, 0) >= 0);
    av_assert0(avfilter_graph_config(graph, NULL) >= 0);

    for (int n = 0; n < 4; ++n) {
        AVFrame *in = av_frame_alloc();
        uint8_t *storage = av_mallocz(64);
        av_assert0(storage);
        in->format = AV_SAMPLE_FMT_S16;
        in->sample_rate = 8000;
        in->nb_samples = in->duration = 4;
        in->pts = n * 4;
        av_channel_layout_default(&in->ch_layout, 1);
        in->buf[0] = av_buffer_create(storage, 64, release, &released, 0);
        av_assert0(in->buf[0]);
        in->data[0] = storage;
        in->linesize[0] = 8;
        if (n != 2)
            av_assert0(av_dict_set(&in->metadata, "key", n == 1 ? "drop" : "keep", 0) >= 0);
        av_assert0(av_buffersrc_add_frame(source, in) >= 0);
        av_frame_free(&in);
        int status = av_buffersink_get_frame(sink, out);
        if (n == 0 || n == 3) {
            av_assert0(status == 0 && out->data[0] == storage && out->pts == n * 4);
            av_frame_unref(out);
        } else {
            av_assert0(status == AVERROR(EAGAIN));
        }
        printf("frame %d: %d buffers released\n", n, released);
    }
    av_assert0(av_buffersrc_add_frame(source, NULL) >= 0);
    av_assert0(av_buffersink_get_frame(sink, out) == AVERROR_EOF);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    av_assert0(released == 4);
}
