/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static void exercise(const char *name, int rounding, int exceptional)
{
    uint64_t pcm[] = {UINT64_C(0x3fc35a70d8aef114), UINT64_C(0xbfe729f742c8fe09),
                            UINT64_C(0x3faa2380d27ad027), UINT64_C(0x3fe30ceb42d00219),
                            UINT64_C(0xbfcff44fa41d0348), UINT64_C(0x8000000000000000)};
    const char *options = "threshold=.2:ratio=4.2:attack=.13:release=1.3:knee=3";
    if (exceptional) {
        pcm[0] = UINT64_C(0x7fefffffffffffff);
        pcm[2] = UINT64_C(0x7ff0000000000000);
        pcm[4] = UINT64_C(0xfff0000000000000);
        options = "mode=upward:detection=peak:threshold=.2:ratio=4.2:attack=.13:release=1.3:knee=3";
    }
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *fx, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    av_assert0(g && in && out && fesetround(rounding) == 0);
    g->nb_threads = 1;
    av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src",
               "sample_rate=48000:time_base=1/96000:sample_fmt=dbl:channel_layout=mono", NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&fx, avfilter_get_by_name(name), "dynamics",
               options, NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, g) >= 0);
    av_assert0(avfilter_link(src, 0, fx, 0) >= 0 && avfilter_link(fx, 0, sink, 0) >= 0 &&
               avfilter_graph_config(g, NULL) >= 0);
    for (int kept = 0; kept < 2; ++kept) {
        int n = 37 + 5 * kept;
        uint64_t saved[42];
        int64_t pts = -31 + kept * 90;
        in->format = AV_SAMPLE_FMT_DBL;
        in->sample_rate = 48000;
        in->nb_samples = n;
        in->pts = pts;
        in->duration = 2 * n;
        av_channel_layout_default(&in->ch_layout, 1);
        av_assert0(av_frame_get_buffer(in, 0) >= 0 && av_dict_set(&in->metadata, "clip", "main", 0) >= 0);
        for (int i = 0; i < n; ++i)
            saved[i] = pcm[(i + kept) % 6];
        uint8_t *original = in->data[0];
        memcpy(original, saved, 8 * n);
        AVBufferRef *hold = kept ? av_buffer_ref(in->buf[0]) : NULL;
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        av_assert0((!kept || hold) && av_buffersrc_add_frame(src, in) >= 0 &&
                   av_buffersink_get_frame(sink, out) == 0);
        uint32_t flags = fetestexcept(FE_ALL_EXCEPT);
        const AVDictionaryEntry *tag = av_dict_get(out->metadata, "clip", NULL, 0);
        av_assert0(tag && !strcmp(tag->value, "main") && out->pts == pts &&
                   out->duration == 2 * n && out->nb_samples == n && (out->data[0] != original) == kept);
        if (kept)
            av_assert0(!memcmp(original, saved, n * 8));
        av_assert0((flags & FE_DIVBYZERO) && fwrite(&flags, sizeof(flags), 1, stdout) == 1 &&
                   fwrite(out->data[0], 8, n, stdout) == n);
        av_buffer_unref(&hold);
        av_frame_unref(out);
    }
    av_assert0(fegetround() == rounding);
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&g);
}

int main(void)
{
    const int rounds[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const char *names[] = {"acompressor", "agate"};
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 4; ++j)
            exercise(names[i], rounds[j], 0);
        exercise(names[i], FE_TONEAREST, 1);
    }
    return 0;
}
