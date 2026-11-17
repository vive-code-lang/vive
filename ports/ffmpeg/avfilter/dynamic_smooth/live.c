/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"

static AVFrame *frame(int count, int64_t pts)
{
    AVFrame *in = av_frame_alloc();
    av_assert0(in);
    in->format = AV_SAMPLE_FMT_DBLP;
    in->sample_rate = 44100;
    in->nb_samples = count;
    in->pts = pts;
    in->duration = count;
    av_channel_layout_default(&in->ch_layout, 2);
    av_assert0(av_frame_get_buffer(in, 0) == 0 && av_dict_set(&in->metadata, "id", "smooth", 0) == 0);
    const uint64_t values[] = { 0x3fd5555555555555, 0xbff0000000000001, 1, 0x8000000000000000,
                                0x3fedcba867543210, 0xbfb1092837465abc, 0x0010000000000000 };
    for (int ch = 0; ch < 2; ch++)
        for (int n = 0; n < count; n++)
            memcpy(in->extended_data[ch] + 8 * n, &values[(n + pts + ch) % 7], 8);
    return in;
}

static void exercise(int rounding)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *fx, *sink;
    AVFrame *out = av_frame_alloc();
    av_assert0(graph && out);
    graph->nb_threads = 1;
    av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src",
                "sample_rate=44100:time_base=1/44100:sample_fmt=dblp:channel_layout=stereo", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("adynamicsmooth"), "fx",
                "sensitivity=0.019:basefreq=40:enable='not(between(n,1,2))'", NULL, graph) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) >= 0);
    av_assert0(avfilter_link(src, 0, fx, 0) >= 0 && avfilter_link(fx, 0, sink, 0) >= 0 &&
               avfilter_graph_config(graph, NULL) >= 0);
    av_assert0(fesetround(rounding) == 0);
    for (int batch = 0; batch < 5; batch++) {
        AVFrame *in = frame(17, 39 + 31 * batch);
        int kept = batch % 2;
        AVBufferRef *hold = kept ? av_buffer_ref(in->buf[0]) : NULL;
        uint8_t *original = in->data[0], saved[17 * 8];
        memcpy(saved, original, sizeof(saved));
        int64_t pts = in->pts;
        if (batch == 2)
            av_assert0(avfilter_process_command(fx, "basefreq", "137.1", NULL, 0, 0) == 0);
        if (batch == 4)
            av_assert0(avfilter_process_command(fx, "sensitivity", "0.09", NULL, 0, 0) == 0);
        av_assert0(av_buffersrc_add_frame(src, in) == 0);
        av_frame_free(&in);
        av_assert0(av_buffersink_get_frame(sink, out) == 0);
        av_assert0((original != out->data[0]) == kept && out->nb_samples == 17 && out->pts == pts &&
                   out->duration == 17 && !strcmp(av_dict_get(out->metadata, "id", NULL, 0)->value, "smooth"));
        if (kept)
            av_assert0(!memcmp(saved, original, sizeof(saved)));
        if (batch == 1 || batch == 2)
            av_assert0(!memcmp(saved, out->data[0], sizeof(saved)));
        for (int ch = 0; ch < 2; ch++)
            av_assert0(fwrite(out->extended_data[ch], 8, 17, stdout) == 17);
        av_frame_unref(out);
        av_buffer_unref(&hold);
    }
    AVFrame *large = frame(12000, 300);
    AVBufferRef *hold = av_buffer_ref(large->buf[0]);
    av_assert0(hold && av_buffersrc_add_frame(src, large) == 0);
    av_frame_free(&large);
    av_max_alloc(16384);
    int status = av_buffersink_get_frame(sink, out);
    av_max_alloc(SIZE_MAX);
    av_assert0(status == AVERROR(ENOMEM));
    av_buffer_unref(&hold);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    av_assert0(fesetround(FE_TONEAREST) == 0);
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    for (int i = 0; i < 4; i++)
        exercise(modes[i]);
}
