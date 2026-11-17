/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The public API can distinguish an independent frame from identical bytes
 * in a forwarded buffer. Keep the source reference live across the graph. */
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/dict.h"

static int check(const char *filter, const char *options, int distinct, int size, int rate, int shrink)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *operation, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    const AVDictionaryEntry *entry;
    int ret = 1;
    if (!graph || !in || !out)
        goto done;
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "src",
                                     "time_base=1/48000:sample_rate=48000:sample_fmt=u8:channel_layout=mono", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&operation, avfilter_get_by_name(filter), "op", options, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(source, 0, operation, 0) < 0 || avfilter_link(operation, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0)
        goto done;
    if (shrink && avfilter_graph_queue_command(graph, "op", "n", "2", 0, 0) < 0)
        goto done;
    in->format = AV_SAMPLE_FMT_U8;
    in->sample_rate = 48000;
    in->nb_samples = 4;
    in->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    in->pts = 123;
    if (av_frame_get_buffer(in, 0) < 0 ||
        av_dict_set(&in->metadata, "origin", "kept frame", 0) < 0)
        goto done;
    memcpy(in->data[0], "Vive", 4);
    if (av_buffersrc_add_frame_flags(source, in, AV_BUFFERSRC_FLAG_KEEP_REF) < 0)
        goto done;
    if (shrink) {
        in->pts = 127;
        if (av_buffersrc_add_frame_flags(source, in, AV_BUFFERSRC_FLAG_KEEP_REF) < 0)
            goto done;
    }
    if (av_buffersrc_close(source, in->pts + 4, 0) < 0 || av_buffersink_get_frame(sink, out) < 0)
        goto done;
    entry = av_dict_get(out->metadata, "origin", NULL, 0);
    if ((out->data[0] != in->data[0]) != distinct || out->nb_samples != size ||
        out->sample_rate != rate || out->pts != 123 || memcmp(out->data[0], "Vive", 4) ||
        !entry || strcmp(entry->value, "kept frame"))
        goto done;
    for (int i = 4; i < size; i++)
        if (out->data[0][i] != 0x80)
            goto done;
    if (shrink) {
        for (int i = 0; i < 4; i += 2) {
            av_frame_unref(out);
            if (av_buffersink_get_frame(sink, out) < 0 || out->nb_samples != 2 ||
                out->pts != 127 + i || memcmp(out->data[0], in->data[0] + i, 2))
                goto done;
        }
    }
    ret = 0;
done:
    if (ret)
        fprintf(stderr, "%s %s: frame buffer, geometry or metadata differs\n", filter, options ? options : "");
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&graph);
    return ret;
}

int main(int argc, char **argv)
{
    return check("acopy", NULL, 1, 4, 48000, 0) ||
           check("aformat", "r=48000|44100", 0, 4, 48000, 0) ||
           check("asetrate", "24000", 0, 4, 24000, 0) ||
           check("asetnsamples", "n=4:p=1", 0, 4, 48000, 0) ||
           check("asetnsamples", "n=7:p=1", 1, 7, 48000, 0) ||
           (argc == 2 && !strcmp(argv[1], "live-size") &&
            check("asetnsamples", "n=4:p=1", 0, 4, 48000, 1));
}
