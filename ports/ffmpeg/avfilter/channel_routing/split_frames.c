/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Exercise the registered filter through libavfilter without a PCM codec
 * between the filter and the observer, so buffer identity remains visible. */
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/error.h"
#include "libavutil/opt.h"

extern const FFFilter ff_af_channelsplit;

static int split(const char *layout_name, const char *selection)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *filter;
    AVChannelLayout layout = {0};
    AVFrame *input = av_frame_alloc(), *output = av_frame_alloc();
    char args[256];
    int ret;

    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "time_base=1/48000:sample_rate=48000:sample_fmt=s16p:channel_layout=%s",
             layout_name);
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "source", args, NULL, graph)) < 0)
        goto done;
    snprintf(args, sizeof(args), "channel_layout=%s:channels=%s", layout_name, selection);
    if ((ret = avfilter_graph_create_filter(&filter, &ff_af_channelsplit.p, "split", args, NULL, graph)) < 0 ||
        (ret = avfilter_link(src, 0, filter, 0)) < 0)
        goto done;
    for (unsigned i = 0; i < filter->nb_outputs; i++) {
        AVFilterContext *sink;
        snprintf(args, sizeof(args), "sink%u", i);
        if ((ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), args, NULL, NULL, graph)) < 0 ||
            (ret = avfilter_link(filter, i, sink, 0)) < 0)
            goto done;
    }
    if ((ret = avfilter_graph_config(graph, NULL)) < 0 ||
        (ret = av_channel_layout_from_string(&layout, layout_name)) < 0)
        goto done;
    if (ff_af_channelsplit.activate(filter) != FFERROR_NOT_READY) {
        ret = AVERROR_BUG;
        goto done;
    }
    ff_inlink_request_frame(filter->outputs[filter->nb_outputs - 1]);
    if (ff_af_channelsplit.activate(filter) != 0 || !ff_outlink_frame_wanted(src->outputs[0])) {
        ret = AVERROR_BUG;
        goto done;
    }
    for (int n = 0; n < 3; n++) {
        const char expected_metadata[] = { (char)('0' + n), 0 };
        input->pts = 1100 + n * 24;
        input->nb_samples = 17 - n;
        input->sample_rate = 48000;
        input->format = AV_SAMPLE_FMT_S16P;
        if ((ret = av_channel_layout_copy(&input->ch_layout, &layout)) < 0 ||
            (ret = av_frame_get_buffer(input, 0)) < 0 ||
            (ret = av_dict_set(&input->metadata, "source_frame", expected_metadata, 0)) < 0)
            goto done;
        for (int c = 0; c < layout.nb_channels; c++)
            input->extended_data[c][0] = n + c;
        if ((ret = av_buffersrc_write_frame(src, input)) < 0)
            goto done;
        for (unsigned i = 0; i < filter->nb_outputs; i++) {
            char name[64];
            AVFilterContext *sink = filter->outputs[i]->dst;
            if ((ret = av_buffersink_get_frame(sink, output)) < 0)
                goto done;
            const enum AVChannel channel = av_channel_layout_channel_from_index(&output->ch_layout, 0);
            const int index = av_channel_layout_index_from_channel(&layout, channel);
            const AVDictionaryEntry *meta = av_dict_get(output->metadata, "source_frame", NULL, 0);
            if (index < 0 || !meta || strcmp(meta->value, expected_metadata) || output->ch_layout.nb_channels != 1 ||
                output->data[0] != input->extended_data[index] || output->extended_data[0] != output->data[0] ||
                output->data[0][0] != n + index || output->pts != input->pts || output->nb_samples != input->nb_samples) {
                ret = AVERROR_BUG;
                goto done;
            }
            av_channel_name(name, sizeof(name), channel);
            printf("%s %s %s %d %d\n", layout_name, selection, name, index, output->nb_samples);
            av_frame_unref(output);
        }
        av_frame_unref(input);
    }
    if (!strcmp(selection, "FC+LFE")) {
        ff_inlink_set_status(filter->outputs[1], AVERROR(EPIPE));
        ret = ff_af_channelsplit.activate(filter);
        if (ret == 0 && ff_outlink_get_status(src->outputs[0]) != AVERROR(EPIPE))
            ret = AVERROR_BUG;
        goto done;
    }
    if ((ret = av_buffersrc_close(src, 1200, 0)) < 0)
        goto done;
    for (unsigned i = 0; i < filter->nb_outputs; i++) {
        ret = av_buffersink_get_frame(filter->outputs[i]->dst, output);
        if (ret != AVERROR_EOF) {
            ret = AVERROR_BUG;
            goto done;
        }
    }
    ret = 0;
done:
    av_frame_free(&output);
    av_frame_free(&input);
    av_channel_layout_uninit(&layout);
    avfilter_graph_free(&graph);
    return ret;
}

int main(void)
{
    int result = split("stereo", "all");
    if (result >= 0)
        result = split("5.1", "FC+LFE");
    if (result >= 0)
        result = split("hexadecagonal", "all");
    if (result >= 0 && split("stereo", "FC") >= 0)
        result = AVERROR_BUG;
    if (result < 0)
        fprintf(stderr, "channelsplit: %s\n", av_err2str(result));
    return result < 0;
}
