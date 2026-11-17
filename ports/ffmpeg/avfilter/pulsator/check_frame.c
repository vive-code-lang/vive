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
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
        AVFilterGraph *g = avfilter_graph_alloc();
        AVFilterContext *inlet, *fx, *sink;
        av_assert0(!fesetround(modes[m]) && g);
        av_assert0(avfilter_graph_create_filter(&inlet, avfilter_get_by_name("abuffer"), "in",
                   "sample_rate=160:sample_fmt=dbl:channel_layout=stereo:time_base=1/160", NULL, g) == 0);
        av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("apulsator"), "fx",
                   "mode=sine:timing=bpm:bpm=192.7:width=.33:offset_r=.371:amount=.679:level_in=.779", NULL, g) == 0);
        av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g) == 0);
        av_assert0(avfilter_link(inlet, 0, fx, 0) == 0 && avfilter_link(fx, 0, sink, 0) == 0);
        av_assert0(avfilter_graph_config(g, NULL) == 0);
        for (int held = 0; held <= 1; ++held) {
            AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
            in->format = AV_SAMPLE_FMT_DBL;
            in->sample_rate = 160;
            av_channel_layout_default(&in->ch_layout, 2);
            in->nb_samples = in->duration = 127;
            in->pts = 127 * held;
            av_assert0(av_frame_get_buffer(in, 0) == 0 && av_dict_set(&in->metadata, "marker", "pulse", 0) == 0);
            double *original = (double *)in->data[0];
            for (int i = 0; i < 2 * 127; ++i)
                original[i] = ((i * 37 + 31) % 113 - 56) * .03125;
            AVBufferRef *keep = held ? av_buffer_ref(in->buf[0]) : NULL;
            av_assert0(av_buffersrc_add_frame(inlet, in) == 0);
            av_frame_free(&in);
            av_assert0(av_buffersink_get_frame(sink, out) == 0);
            av_assert0((out->data[0] != (uint8_t *)original) == held);
            av_assert0(out->pts == 127 * held && out->nb_samples == 127 && out->duration == 127);
            av_assert0(!strcmp(av_dict_get(out->metadata, "marker", NULL, 0)->value, "pulse"));
            av_assert0(fwrite(out->data[0], 16, 127, stdout) == 127);
            av_buffer_unref(&keep);
            av_frame_free(&out);
        }
        avfilter_graph_free(&g);
    }
}
