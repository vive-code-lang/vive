/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Observe what the registered filter does to its inputs and the caller's FP environment. */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/avassert.h"

static uint64_t sample(int width, int stream, int i, int kind)
{
    const uint64_t sign = UINT64_C(1) << (width * 8 - 1);
    const uint64_t one = width == 4 ? UINT32_C(0x3f800000) : UINT64_C(0x3ff0000000000000);
    const uint64_t inf = width == 4 ? UINT32_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
    const uint64_t quiet = width == 4 ? UINT32_C(0x00400000) : UINT64_C(0x0008000000000000);
    switch (kind) {
    case 1:
        if (i >= 7 && i <= 13)
            return inf | ((i + stream) % 3 ? quiet : 0) | (stream ? sign : 0) | (1 + i + stream * 256);
        break;
    case 2:
        if (i >= 7 && i <= 13) {
            const uint64_t extremes[] = {inf - 1, sign | inf, 1, sign, inf};
            return extremes[(i + stream) % 5];
        }
        break;
    case 3:
        if (i < 19 && !stream)
            return i < 8 ? 0 : one | (i & 1 ? sign : 0);
        break;
    }
    return one + ((i * 47 + stream * 431) % 997) * ((one & -one) >> 10) + ((i + stream) % 3 ? 0 : sign);
}

static void exercise(enum AVSampleFormat fmt, int rounding, int kind)
{
    const int width = av_get_bytes_per_sample(fmt);
    const char *name = av_get_sample_fmt_name(fmt);
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *sources[2], *filter, *sink;
    AVFrame *in[2] = {av_frame_alloc(), av_frame_alloc()}, *out = av_frame_alloc();
    av_assert0(graph && in[0] && in[1] && out && fesetround(rounding) == 0);
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    char format[100];
    snprintf(format, sizeof(format), "time_base=1/96000:sample_rate=48000:sample_fmt=%s:channel_layout=mono", name);
    av_assert0(avfilter_graph_create_filter(&filter, avfilter_get_by_name("aap"), "aap",
               kind == 3 ? "order=2:projection=4:mu=.625:delta=0:out_mode=e"
                         : "order=5:projection=3:mu=.625:delta=.015625:out_mode=e", NULL, graph) >= 0);
    for (int j = 0; j < 2; ++j) {
        av_assert0(avfilter_graph_create_filter(&sources[j], avfilter_get_by_name("abuffer"),
                   j ? "desired" : "input", format, NULL, graph) >= 0 && avfilter_link(sources[j], 0, filter, j) >= 0);
    }
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) >= 0 &&
               avfilter_link(filter, 0, sink, 0) >= 0 && avfilter_graph_config(graph, NULL) >= 0);
    for (int frame = 0, pos = 0; frame < 4; ++frame) {
        const int n = 7 + frame;
        uint8_t saved[2][10 * sizeof(double)];
        uintptr_t address[2];
        for (int j = 0; j < 2; ++j) {
            AVFrame *f = in[j];
            f->format = fmt;
            f->nb_samples = n;
            f->sample_rate = 48000;
            f->pts = -93 + 2 * pos + 7 * j;
            f->duration = 2 * n;
            av_channel_layout_default(&f->ch_layout, 1);
            av_assert0(av_frame_get_buffer(f, 0) >= 0 && av_dict_set(&f->metadata, "clip", j ? "side" : "main", 0) >= 0);
            address[j] = (uintptr_t)f->data[0];
            for (int i = 0; i < n; ++i) {
                uint64_t bits = sample(width, j, pos + i, kind);
                if (width == 4) {
                    uint32_t v = bits;
                    memcpy(f->data[0] + width*i, &v, width);
                } else
                    memcpy(f->data[0] + width*i, &bits, width);
            }
            memcpy(saved[j], f->data[0], n * width);
            av_assert0(av_buffersrc_add_frame_flags(sources[j], f, frame & (1 << j) ? AV_BUFFERSRC_FLAG_KEEP_REF : 0) >= 0);
        }
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        av_assert0(av_buffersink_get_frame(sink, out) == 0);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        av_assert0(fegetround() == rounding && (flags & FE_DIVBYZERO));
        const AVDictionaryEntry *tag = av_dict_get(out->metadata, "clip", NULL, 0);
        printf("%s %d %d %d flags=%x pts=%"PRId64" dur=%"PRId64" n=%d tag=%s refs=%d/%d ",
               name, rounding, kind, frame, flags, out->pts, out->duration, out->nb_samples,
               tag ? tag->value : "-", (uintptr_t)out->data[0] == address[0], (uintptr_t)out->data[0] == address[1]);
        for (int j = 0; j < 2; ++j) {
            if (frame & (1 << j))
                av_assert0(!memcmp(in[j]->data[0], saved[j], n * width));
            av_frame_unref(in[j]);
        }
        for (int i = 0; i < width * out->nb_samples; ++i)
            printf("%02x", out->data[0][i]);
        putchar('\n');
        av_frame_unref(out);
        pos += n;
    }
    av_frame_free(&in[0]);
    av_frame_free(&in[1]);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (int d = 0; d < 2; ++d)
        for (int i = 0; i < 4; ++i)
            for (int kind = 0; kind < 4; ++kind)
                exercise(d ? AV_SAMPLE_FMT_DBLP : AV_SAMPLE_FMT_FLTP, modes[i], kind);
    return 0;
}
