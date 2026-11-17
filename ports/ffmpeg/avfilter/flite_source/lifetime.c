/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/filters.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

struct speech {
    AVFilterGraph *graph;
    AVFilterContext *source, *sink;
};

static struct speech open_speech(const char *options)
{
    struct speech s = { .graph = avfilter_graph_alloc() };
    av_assert0(s.graph);
    s.graph->nb_threads = 1;
    av_assert0(avfilter_graph_create_filter(&s.source, avfilter_get_by_name("flite"),
                                           "speech", options, NULL, s.graph) == 0);
    av_assert0(avfilter_graph_create_filter(&s.sink, avfilter_get_by_name("abuffersink"),
                                           "sink", NULL, NULL, s.graph) == 0);
    av_assert0(avfilter_link(s.source, 0, s.sink, 0) == 0);
    av_assert0(avfilter_graph_config(s.graph, NULL) == 0);
    return s;
}

static void drain(struct speech *s)
{
    AVFrame *frame = av_frame_alloc();
    int64_t samples = 0;
    int status;
    av_assert0(frame);
    while ((status = av_buffersink_get_frame(s->sink, frame)) >= 0) {
        av_assert0(frame->pts == samples && frame->format == AV_SAMPLE_FMT_S16 &&
                   frame->ch_layout.nb_channels == 1 && frame->nb_samples > 0);
        fwrite(&frame->pts, sizeof(frame->pts), 1, stdout);
        fwrite(&frame->sample_rate, sizeof(frame->sample_rate), 1, stdout);
        fwrite(&frame->nb_samples, sizeof(frame->nb_samples), 1, stdout);
        fwrite(frame->data[0], 2, frame->nb_samples, stdout);
        samples += frame->nb_samples;
        av_frame_unref(frame);
    }
    av_assert0(samples > 0 && status == AVERROR_EOF);
    av_assert0(av_buffersink_get_frame(s->sink, frame) == AVERROR_EOF);
    av_frame_free(&frame);
}

int main(void)
{
    struct speech first = open_speech("v=kal:text=First"), second = open_speech("v=kal:n=113:text=Second\nThird");
    const FFFilter *filter = fffilter(second.source->filter);

    /* Both graphs retain the same voice. The survivor synthesizes its next
     * line after the first graph releases its reference. */
    avfilter_graph_free(&first.graph);
    av_assert0(filter->activate(second.source) == FFERROR_NOT_READY);
    ff_inlink_request_frame(second.source->outputs[0]);
    av_max_alloc(1);
    int error = filter->activate(second.source);
    av_max_alloc(INT_MAX);
    av_assert0(error == AVERROR(ENOMEM));
    drain(&second);
    avfilter_graph_free(&second.graph);

    /* Reacquire after the last reference unregistered this voice. */
    struct speech reopened = open_speech("voice=kal:nb_samples=997:text=Reopened");
    drain(&reopened);
    avfilter_graph_free(&reopened.graph);
    return ferror(stdout) != 0;
}
