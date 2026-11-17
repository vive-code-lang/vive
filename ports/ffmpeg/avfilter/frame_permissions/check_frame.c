/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static void release(void *opaque, uint8_t *data)
{
    ++*(int *)opaque;
    av_free(data);
}

static AVFrame *input(int samples, int pts, int *released)
{
    AVFrame *in = av_frame_alloc();
    uint8_t *data = av_mallocz((size_t)samples * 2 + 64);
    av_assert0(in && data);
    in->format = AV_SAMPLE_FMT_S16;
    in->sample_rate = 8000;
    in->nb_samples = in->duration = samples;
    in->pts = pts;
    av_channel_layout_default(&in->ch_layout, 1);
    data[0] = 123;
    in->buf[0] = av_buffer_create(data, (size_t)samples * 2 + 64, release, released, 0);
    av_assert0(in->buf[0]);
    in->data[0] = data;
    in->linesize[0] = samples * 2;
    av_assert0(av_dict_set(&in->metadata, "key", "original", 0) >= 0);
    return in;
}

int main(void)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *effect, *sink;
    AVFrame *out = av_frame_alloc();
    const char *modes[] = { "none", "ro", "rw", "toggle" };
    int released = 0;
    av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in",
               "sample_rate=8000:time_base=1/8000:sample_fmt=s16:channel_layout=mono", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&effect, avfilter_get_by_name("aperms"), "access",
                                            "mode=none:seed=3", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out",
                                            NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(source, 0, effect, 0) >= 0 && avfilter_link(effect, 0, sink, 0) >= 0);
    av_assert0(avfilter_graph_config(graph, NULL) >= 0);
    for (int mode = 0; mode < 4; ++mode) {
        av_assert0(avfilter_process_command(effect, "mode", modes[mode], NULL, 0, 0) == 0);
        for (int held = 0; held <= 1; ++held) {
            int pts = 17 * mode + held * 3;
            AVFrame *in = input(4, pts, &released);
            AVBufferRef *owner = held ? av_buffer_ref(in->buf[0]) : NULL;
            uint8_t *original = in->data[0];
            av_assert0(av_buffersrc_add_frame(source, in) >= 0);
            av_frame_free(&in);
            av_assert0(av_buffersink_get_frame(sink, out) == 0);
            int copied = out->data[0] != original;
            av_assert0(copied == (held && (mode == 2 || mode == 3)));
            av_assert0(out->pts == pts && out->nb_samples == 4 && out->data[0][0] == 123);
            av_assert0(!strcmp(av_dict_get(out->metadata, "key", NULL, 0)->value, "original"));
            printf("%s shared=%d copied=%d writable=%d\n", modes[mode], held, copied, av_frame_is_writable(out));
            av_frame_unref(out);
            av_buffer_unref(&owner);
        }
    }
    av_assert0(released == 8);
    av_assert0(avfilter_process_command(effect, "mode", "rw", NULL, 0, 0) == 0);
    AVFrame *in = input(32768, 75, &released);
    AVBufferRef *owner = av_buffer_ref(in->buf[0]);
    av_assert0(av_buffersrc_add_frame(source, in) >= 0);
    av_frame_free(&in);
    av_max_alloc(16384);
    int ret = av_buffersink_get_frame(sink, out);
    av_max_alloc(SIZE_MAX);
    av_assert0(ret == AVERROR(ENOMEM));
    av_buffer_unref(&owner);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    printf("refusal released input: %d\n", released - 8);
}
