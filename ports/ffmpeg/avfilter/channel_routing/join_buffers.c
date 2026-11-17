/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise a shared source plane followed by a plane from a distinct buffer. */
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/channel_layout.h"

static int filter(AVFilterGraph *graph, AVFilterContext **ctx, const char *kind, const char *name, const char *args)
{
    return avfilter_graph_create_filter(ctx, avfilter_get_by_name(kind), name, args, NULL, graph);
}

static int feed(AVFilterContext *input, int16_t sample)
{
    AVFrame *f = av_frame_alloc();
    if (!f)
        return AVERROR(ENOMEM);
    f->format = AV_SAMPLE_FMT_S16P;
    f->sample_rate = 48000;
    av_channel_layout_default(&f->ch_layout, 1);
    f->nb_samples = 1;
    f->pts = 42;
    int rc = av_frame_get_buffer(f, 0);
    if (rc >= 0) {
        memcpy(f->data[0], &sample, sizeof(sample));
        rc = av_buffersrc_add_frame(input, f);
    }
    av_frame_free(&f);
    return rc;
}

int main(void)
{
    const char *audio = "time_base=1/48000:sample_rate=48000:sample_fmt=s16p:channel_layout=mono";
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *lhs, *rhs, *join, *sink;
    AVFrame *out = av_frame_alloc();
    int rc = 1;
    if (!graph || !out || filter(graph, &lhs, "abuffer", "left", audio) < 0 ||
        filter(graph, &rhs, "abuffer", "right", audio) < 0 ||
        filter(graph, &join, "join", "join", "inputs=2:channel_layout=2.1:map=0.0-FL|0.0-FR|1.0-LFE") < 0 ||
        filter(graph, &sink, "abuffersink", "sink", NULL) < 0 ||
        avfilter_link(lhs, 0, join, 0) < 0 || avfilter_link(rhs, 0, join, 1) < 0 ||
        avfilter_link(join, 0, sink, 0) < 0 || avfilter_graph_config(graph, NULL) < 0 ||
        feed(lhs, 123) < 0 || feed(rhs, 456) < 0 || av_buffersink_get_frame(sink, out) < 0)
        goto done;
    if (out->ch_layout.nb_channels != 3 || out->pts != 42 || out->nb_samples != 1)
        goto done;
    if (out->extended_data[0] != out->extended_data[1])
        goto done;
    for (int i = 0; i < 3; i++) {
        int16_t sample;
        if (!av_frame_get_plane_buffer(out, i)) {
            fprintf(stderr, "output plane %d has no owning buffer reference\n", i);
            rc = 2;
            goto done;
        }
        memcpy(&sample, out->extended_data[i], sizeof(sample));
        if (sample != (i < 2 ? 123 : 456))
            goto done;
    }
    puts("three readable output planes retain both distinct source buffers");
    rc = 0;
done:
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return rc;
}
