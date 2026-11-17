/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

int main(int argc, char **argv)
{
    int tail = argc == 2 && !strcmp(argv[1], "tail");
    int adjusted = argc == 2 && !strcmp(argv[1], "updated");
    int padded = argc == 2 && !strcmp(argv[1], "padded");
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
        AVFilterGraph *g = avfilter_graph_alloc();
        AVFilterContext *src, *fx, *snk;
        AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
        int count = tail ? 139 : 192;
        float *data = av_calloc(count, sizeof(*data));
        av_assert0(g && in && out && data && fesetround(modes[m]) == 0);
        g->nb_threads = 1;
        av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "in",
                     "sample_rate=48000:time_base=1/48000:sample_fmt=fltp:channel_layout=mono", NULL, g) == 0);
        av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("apsyclip"), "fx",
                     adjusted ? "clip=.67:iterations=3:adaptive=.81:level_in=3.2" : "clip=.67:iterations=7:adaptive=.81:level_in=3.2", NULL, g) == 0);
        av_assert0(avfilter_graph_create_filter(&snk, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g) == 0);
        av_assert0(avfilter_link(src, 0, fx, 0) == 0 && avfilter_link(fx, 0, snk, 0) == 0);
        av_assert0(avfilter_graph_config(g, NULL) == 0);
        if (adjusted) av_assert0(avfilter_process_command(fx, "iterations", "7", NULL, 0, 0) == 0);
        in->format = AV_SAMPLE_FMT_FLTP;
        in->nb_samples = in->duration = count;
        in->sample_rate = 48000;
        in->pts = 13;
        av_channel_layout_default(&in->ch_layout, 1);
        in->buf[0] = av_buffer_create((uint8_t *)data, count * sizeof(*data), av_buffer_default_free, NULL, 0);
        av_assert0(in->buf[0]);
        in->data[0] = (uint8_t *)data;
        in->linesize[0] = count * sizeof(*data);
        for (int i = 0; i < (tail || padded ? 139 : count); ++i)
            data[i] = ((i * 19) % 37 - 18) * .1875f;
        av_assert0(av_dict_set(&in->metadata, "tag", "limiter", 0) == 0);
        av_assert0(av_buffersrc_write_frame(src, in) == 0 && av_buffersrc_close(src, 13 + count, 0) == 0);
        int total = 0, ret;
        while ((ret = av_buffersink_get_frame(snk, out)) == 0) {
            av_assert0(out->data[0] != in->data[0] && out->pts == 13 + total && out->nb_samples <= 64);
            av_assert0(!strcmp(av_dict_get(out->metadata, "tag", NULL, 0)->value, "limiter"));
            int n = padded && total + out->nb_samples > 139 ? 139 - total : out->nb_samples;
            av_assert0(fwrite(out->data[0], sizeof(float), n, stdout) == (size_t)n);
            total += out->nb_samples;
            av_frame_unref(out);
        }
        av_assert0(ret == AVERROR_EOF && total == count && data[0] == -3.375f);
        av_frame_free(&in);
        av_frame_free(&out);
        avfilter_graph_free(&g);
    }
    return 0;
}
