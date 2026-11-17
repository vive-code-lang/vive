/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../../h26x/tests/lcevc_groups.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

typedef struct FilterGroup {
    AVFilterGraph *graph;
    AVFilterContext *source, *sink;
} FilterGroup;

static int connect_filter(FilterGroup *g, const AVFrame *frame, AVRational tb)
{
    AVFilterContext *enhance;
    char args[256];
    g->graph = avfilter_graph_alloc();
    if (!g->graph)
        return AVERROR(ENOMEM);
    snprintf(args, sizeof(args), "video_size=%dx%d:pix_fmt=%d:time_base=%d/%d:pixel_aspect=%d/%d",
             frame->width, frame->height, frame->format, tb.num, tb.den,
             frame->sample_aspect_ratio.num, frame->sample_aspect_ratio.den);
    int ret = avfilter_graph_create_filter(&g->source, avfilter_get_by_name("buffer"), "base",
                                           args, NULL, g->graph);
    if (ret < 0)
        return ret;
    if ((ret = avfilter_graph_create_filter(&enhance, avfilter_get_by_name("lcevc"), "enhance",
                                            NULL, NULL, g->graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&g->sink, avfilter_get_by_name("buffersink"), "decoded",
                                            NULL, NULL, g->graph)) < 0 ||
        (ret = avfilter_link(g->source, 0, enhance, 0)) < 0 ||
        (ret = avfilter_link(enhance, 0, g->sink, 0)) < 0)
        return ret;
    return avfilter_graph_config(g->graph, NULL);
}

static int enhance(void *opaque, AVFrame *frame, int width, int height, AVRational tb)
{
    FilterGroup *g = opaque;
    if (frame && !av_frame_get_side_data(frame, AV_FRAME_DATA_LCEVC))
        return AVERROR_INVALIDDATA;
    if (!g->graph) {
        if (!frame)
            return AVERROR_INVALIDDATA;
        int ret = connect_filter(g, frame, tb);
        if (ret < 0)
            return ret;
    }
    int ret = av_buffersrc_add_frame_flags(g->source, frame, AV_BUFFERSRC_FLAG_KEEP_REF);
    if (ret < 0)
        return ret;
    AVFrame *out = av_frame_alloc();
    if (!out)
        return AVERROR(ENOMEM);
    while (!(ret = av_buffersink_get_frame(g->sink, out))) {
        ret = av_frame_get_side_data(out, AV_FRAME_DATA_LCEVC) ? AVERROR_INVALIDDATA :
              test_lcevc_pixels(out, width, height);
        av_frame_unref(out);
        if (ret < 0)
            break;
    }
    av_frame_free(&out);
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

int main(int argc, char **argv)
{
    FilterGroup group = {0};
    int ret = test_lcevc_group(argv[1], 1, enhance, &group);
    avfilter_graph_free(&group.graph);
    return ret;
}
