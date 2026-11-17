/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"

static float source(int position, int channel)
{
    uint32_t bits = (position + 13u * channel) * UINT32_C(2654435761);
    return position < 37 ? 0.f : ((int)(bits >> 12) - 524288) * 0x1p-20f;
}

static int drain(AVFilterContext *sink, AVFrame *frame, int *position, uintptr_t input, int expect_alias)
{
    int ret;
    while ((ret = av_buffersink_get_frame(sink, frame)) >= 0) {
        const AVDictionaryEntry *entry = NULL;
        int alias = input ? input == (uintptr_t)frame->extended_data[0] : -1;
        if ((expect_alias >= 0 && alias != expect_alias) || frame->pts != 470 + *position)
            return AVERROR_INVALIDDATA;
        for (int ch = 0; ch < 2; ch++)
            for (int n = 0; n < frame->nb_samples; n++)
                if (((const float *)frame->extended_data[ch])[n] != source(*position + n, ch))
                    return AVERROR_INVALIDDATA;
        printf("frame %"PRId64" %"PRId64" %d %d\n", frame->pts, frame->duration, frame->nb_samples, alias);
        while ((entry = av_dict_iterate(frame->metadata, entry)))
            printf("%s=%s\n", entry->key, entry->value);
        *position += frame->nb_samples;
        av_frame_unref(frame);
    }
    return ret;
}

int main(int argc, char **argv)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int chunks[] = { 32, 32, 9, 23, 32, 64, 7 };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *filter, *sink;
    AVFrame *out = av_frame_alloc(), *in = NULL, *held = NULL;
    int position = 0, emitted = 0, result = 1;
    char settings[160];
    if (!graph || !out || argc != 4 || fesetround(modes[atoi(argv[1])]))
        goto done;
    graph->nb_threads = 1;
    snprintf(settings, sizeof(settings), "win_size=64:win_func=%s:overlap=0.5:measure=%s", argv[3], argv[2]);
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "source",
                                     "sample_fmt=fltp:sample_rate=44101:time_base=1/44101:channel_layout=stereo",
                                     NULL, graph) < 0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name("aspectralstats"), "stats", settings, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(src, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0 ||
        drain(sink, out, &emitted, 0, -1) != AVERROR(EAGAIN))
        goto done;

    for (int i = 0; i < (int)(sizeof(chunks) / sizeof(*chunks)); i++) {
        uintptr_t plane;
        int count = chunks[i], keep = i == 1 || i == 4;
        in = av_frame_alloc();
        if (!in) goto done;
        in->format = AV_SAMPLE_FMT_FLTP;
        in->sample_rate = 44101;
        in->nb_samples = count;
        in->pts = 470 + position;
        in->duration = count;
        in->time_base = (AVRational){ 1, 44101 };
        av_channel_layout_default(&in->ch_layout, 2);
        if (av_frame_get_buffer(in, 0) < 0 || av_dict_set_int(&in->metadata, "input.frame", i, 0) < 0)
            goto done;
        for (int ch = 0; ch < 2; ch++)
            for (int n = 0; n < count; n++)
                ((float *)in->extended_data[ch])[n] = source(position + n, ch);
        plane = (uintptr_t)in->extended_data[0];
        if (keep && !(held = av_frame_clone(in)))
            goto done;
        if (av_buffersrc_add_frame(src, in) < 0)
            goto done;
        av_frame_free(&in);
        if (drain(sink, out, &emitted, count == 32 ? plane : 0, count == 32 ? !keep : -1) != AVERROR(EAGAIN))
            goto done;
        if (held && (av_dict_count(held->metadata) != 1 ||
                     !av_dict_get(held->metadata, "input.frame", NULL, 0)))
            goto done;
        av_frame_free(&held);
        position += count;
    }
    if (av_buffersrc_close(src, 470 + position, 0) < 0 ||
        drain(sink, out, &emitted, 0, -1) != AVERROR_EOF || emitted != position)
        goto done;
    result = 0;
done:
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return result;
}
