/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

int main(void)
{
    const char *windows[] = { "rect", "hann", "kaiser" };
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned mode = 0; mode < sizeof(modes) / sizeof(*modes); ++mode) {
        for (unsigned win = 0; win < sizeof(windows) / sizeof(*windows); ++win) {
            AVFilterGraph *g = avfilter_graph_alloc();
            AVFilterContext *source, *fx, *sink;
            AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
            char opts[96];
            snprintf(opts, sizeof(opts), "win_size=32:overlap=.5:win_func=%s:real=re*0.79:imag=im*0.79", windows[win]);
            av_assert0(g && in && out && fesetround(modes[mode]) == 0);
            g->nb_threads = 1;
            av_assert0(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in",
                       "sample_rate=48000:sample_fmt=fltp:channel_layout=mono:time_base=1/48000", NULL, g) == 0);
            av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("afftfilt"), "fft", opts, NULL, g) == 0);
            av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g) == 0);
            av_assert0(avfilter_link(source, 0, fx, 0) == 0 && avfilter_link(fx, 0, sink, 0) == 0);
            av_assert0(avfilter_graph_config(g, NULL) == 0);
            in->format = AV_SAMPLE_FMT_FLTP;
            in->sample_rate = 48000;
            in->nb_samples = in->duration = 129;
            in->pts = 31;
            av_channel_layout_default(&in->ch_layout, 1);
            av_assert0(av_frame_get_buffer(in, 0) == 0 && av_dict_set(&in->metadata, "fft", "probe", 0) == 0);
            float *original = (float *)in->data[0];
            for (int i = 0; i < 129; ++i) original[i] = ((i * 61) % 109 - 54) * .015625f;
            av_assert0(av_buffersrc_write_frame(source, in) == 0 && av_buffersrc_close(source, 160, 0) == 0);
            int samples = 0, status;
            while ((status = av_buffersink_get_frame(sink, out)) == 0) {
                av_assert0(out->data[0] != in->data[0] && out->pts == 31 + samples && out->nb_samples <= 16);
                av_assert0(!strcmp(av_dict_get(out->metadata, "fft", NULL, 0)->value, "probe"));
                av_assert0(fwrite(out->data[0], sizeof(float), out->nb_samples, stdout) == (size_t)out->nb_samples);
                samples += out->nb_samples;
                av_frame_unref(out);
            }
            av_assert0(status == AVERROR_EOF && samples == 129 && original[0] == -.84375f);
            av_frame_free(&in);
            av_frame_free(&out);
            avfilter_graph_free(&g);
        }
    }
    return 0;
}
