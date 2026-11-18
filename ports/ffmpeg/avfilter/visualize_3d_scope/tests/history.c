/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/filters.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

typedef struct { int id, released; } Sample;
static void released(void *opaque, uint8_t *data)
{
    Sample *sample = opaque;
    av_assert0(!sample->released);
    sample->released = 1;
    av_free(data);
}
static void publish(AVFilterContext *source, Sample *sample)
{
    AVFrame *input = av_frame_alloc();
    float *value = av_malloc(sizeof(*value));
    av_assert0(input && value);
    *value = (sample->id % 5 - 2) * 0.05f;
    input->format = AV_SAMPLE_FMT_FLTP;
    input->sample_rate = 8000;
    input->nb_samples = 1;
    input->pts = sample->id;
    av_channel_layout_default(&input->ch_layout, 1);
    input->buf[0] = av_buffer_create((uint8_t *)value, sizeof(*value), released, sample, 0);
    av_assert0(input->buf[0]);
    input->data[0] = input->buf[0]->data;
    input->linesize[0] = sizeof(*value);
    av_assert0(av_buffersrc_add_frame(source, input) >= 0);
    av_frame_free(&input);
}
static void history(const char *options, int fault)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *scope, *sink;
    AVFrame *output = av_frame_alloc();
    Sample samples[63] = {0};
    int valid = 0;
    av_assert0(graph && output);
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "source",
        "time_base=1/8000:sample_rate=8000:sample_fmt=fltp:channel_layout=mono", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&scope, avfilter_get_by_name("a3dscope"), "scope", options, NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, scope, 0) >= 0 && avfilter_link(scope, 0, sink, 0) >= 0);
    av_assert0(avfilter_graph_config(graph, NULL) >= 0);
    for (int i = 0; i < 63; i++) {
        samples[i].id = i;
        publish(source, &samples[i]);
        if (fault && i == 60) {
            av_max_alloc(1);
            int rc = ff_filter_activate(scope);
            av_max_alloc(INT_MAX);
            av_assert0(rc == AVERROR(ENOMEM) && samples[i].released);
        } else {
            av_assert0(av_buffersink_get_frame(sink, output) >= 0);
            av_assert0(output->format == AV_PIX_FMT_RGBA && output->pts == i && output->duration == 1);
            av_frame_unref(output);
            ++valid;
        }
        int total = 0;
        for (int j = 0; j <= i; j++) total += samples[j].released;
        av_assert0(total == i + 1 - FFMIN(59, valid));
    }
    ff_avfilter_link_set_in_status(source->outputs[0], AVERROR(EIO), 319);
    av_assert0(av_buffersink_get_frame(sink, output) == AVERROR(EIO));
    int code; int64_t pts;
    ff_inlink_acknowledge_status(sink->inputs[0], &code, &pts);
    av_assert0(code == AVERROR(EIO) && pts == 319);
    av_frame_free(&output);
    avfilter_graph_free(&graph);
    for (int i = 0; i < 63; i++) av_assert0(samples[i].released);
    printf("%d/63 pictures, all input references released, EIO at 319\n", valid);
}
int main(void)
{
    history("s=17x13:r=8000:length=1", 0);
    history("s=17x13:r=8000:length=60", 1);
    return 0;
}
