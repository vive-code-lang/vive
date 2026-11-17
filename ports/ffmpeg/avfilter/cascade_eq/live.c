/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "libavutil/avassert.h"
#include "../held_audio_test.h"

/* A crossover at Nyquist bypasses the filter even when the buffer is held.
 * Moving it back below Nyquist must produce a separately owned frame. */
static void crossover(void)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *fx, *sink;
    av_assert0(g);
    av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src",
                "sample_rate=48000:time_base=1/48000:sample_fmt=dblp:channel_layout=mono", NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name("asupercut"), "eq",
                "cutoff=24000", NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, g) >= 0);
    av_assert0(avfilter_link(src, 0, fx, 0) >= 0 && avfilter_link(fx, 0, sink, 0) >= 0 && avfilter_graph_config(g, NULL) >= 0);
    for (int batch = 0; batch < 3; batch++) {
        AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
        av_assert0(in && out);
        if (batch == 1)
            av_assert0(avfilter_process_command(fx, "cutoff", "20060", NULL, 0, 0) >= 0);
        if (batch == 2)
            av_assert0(avfilter_process_command(fx, "unknown-command", "0", NULL, 0, 0) < 0);
        in->format = AV_SAMPLE_FMT_DBLP;
        in->sample_rate = 48000;
        in->nb_samples = 4;
        in->pts = 73 + 4*batch;
        av_channel_layout_default(&in->ch_layout, 1);
        av_assert0(av_frame_get_buffer(in, 0) == 0);
        const double wave[] = { .75, -.125, .625, -.75 };
        memcpy(in->data[0], wave, sizeof(wave));
        av_assert0(av_buffersrc_write_frame(src, in) >= 0 && av_buffersink_get_frame(sink, out) >= 0);
        av_assert0((in->data[0] == out->data[0]) == !batch && in->pts == out->pts);
        av_assert0((memcmp(out->data[0], wave, sizeof(wave)) == 0) == !batch);
        av_frame_free(&out);
        av_frame_free(&in);
    }
    avfilter_graph_free(&g);
}

int main(void)
{
    const char *const names[] = { "asubcut", "asupercut", "asuperpass", "asuperstop", "atilt" };
    const char *const options[] = { "cutoff=19:order=7", "cutoff=20717:order=8", "centerf=431:order=7:qfactor=3",
                                    "centerf=5371:order=16:qfactor=1.75", "freq=617:order=17:slope=-.84:width=840:level=2.4" };
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    const uint32_t binary32[] = { 0x3eaaaaab, 0xbf800001, 1, 0x80000000, 0x3f6e5d43, 0xbd195870 };
    const uint64_t binary64[] = { 0x3fd5555555555555, 0xbff0000000000001, 1, 0x8000000000000000,
                                0x3fedcba867543210, 0xbfb1092837465abc };
    for (int r = 0; r < 4; r++) {
        av_assert0(fesetround(modes[r]) == 0);
        for (int f = 0; f < 5; f++) {
            av_assert0(held_audio_row(names[f], options[f], AV_SAMPLE_FMT_FLTP, 48000, binary32, 6, 127) == 0);
            av_assert0(held_audio_row(names[f], options[f], AV_SAMPLE_FMT_DBLP, 48000, binary64, 6, 127) == 0);
        }
    }
    av_assert0(fesetround(FE_TONEAREST) == 0);
    crossover();
}
