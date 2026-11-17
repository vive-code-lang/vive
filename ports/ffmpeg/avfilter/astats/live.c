/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/mem.h"

extern const FFFilter ff_af_astats;
static AVFilterContext *watch;
static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };

static void statistics(void *ctx, int level, const char *format, va_list args)
{
    if (ctx == watch && level == AV_LOG_INFO)
        vprintf(format, args);
}

static void fill(AVFrame *f, unsigned frame)
{
    static const uint64_t wide[] = { 0, INT64_MAX, (uint64_t)INT64_MIN, 3, -5ULL, 0x100000000003ULL, 0 };
    static const uint32_t single[] = { 0, 0x80000000, 0x3f800000, 0xbf000000, 1,
                                       0x80000004, 0x3eaaaaab, 0xbeaaaaab, 0x7fc00011 };
    int planar = av_sample_fmt_is_planar(f->format);
    for (int i = 0; i < f->nb_samples; i++)
        for (int c = 0; c < 2; c++) {
            uint8_t *plane = f->extended_data[planar ? c : 0];
            int index = planar ? i : i * 2 + c;
            unsigned j = i + frame * 5 + 2 * c;
            if (f->format == AV_SAMPLE_FMT_S64P)
                memcpy(plane + index * 8, &wide[j % FF_ARRAY_ELEMS(wide)], 8);
            else
                memcpy(plane + index * 4, &single[j % FF_ARRAY_ELEMS(single)], 4);
        }
}

static int run(enum AVSampleFormat format, unsigned mode, int allocation_case)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *stats, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    char args[192];
    int ret;

    graph->nb_threads = 1;
    fesetround(modes[mode]);
    int rate = allocation_case ? 8000 : 1000;
    snprintf(args, sizeof(args), "time_base=1/%d:sample_rate=%d:channel_layout=stereo:sample_fmt=%s",
             rate, rate, av_get_sample_fmt_name(format));
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "in", args, NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&stats, &ff_af_astats.p, "stats",
                                           allocation_case ? "length=1" : "length=0.0025:metadata=1:reset=3", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, graph)) < 0 ||
        (ret = avfilter_link(src, 0, stats, 0)) < 0 || (ret = avfilter_link(stats, 0, sink, 0)) < 0)
        goto done;

    /* FFmpeg admits each one-second stereo window under its public
     * per-allocation limit even though a single combined slab exceeds it. */
    if (allocation_case)
        av_max_alloc(256 * 1024);
    ret = avfilter_graph_config(graph, NULL);
    if (allocation_case) {
        av_max_alloc(INT_MAX);
        printf("one-second stereo allocation: %d\n", ret);
        goto done;
    }
    if (ret < 0)
        goto done;
    watch = stats;
    for (int n = 0; n < 4; n++) {
        in->format = format;
        in->sample_rate = 1000;
        in->nb_samples = 1 + n * 2;
        in->pts = n == 2 ? AV_NOPTS_VALUE : 10 * n;
        if ((ret = av_channel_layout_from_string(&in->ch_layout, "stereo")) < 0 ||
            (ret = av_frame_get_buffer(in, 0)) < 0)
            goto done;
        fill(in, n);
        fesetround(modes[(mode + n) % FF_ARRAY_ELEMS(modes)]);
        if ((ret = av_buffersrc_write_frame(src, in)) < 0 || (ret = av_buffersink_get_frame(sink, out)) < 0)
            goto done;
        for (int i = 0; i < (av_sample_fmt_is_planar(format) ? 2 : 1); i++)
            if (out->extended_data[i] != in->extended_data[i]) {
                ret = AVERROR_BUG;
                goto done;
            }
        if (in->pts != out->pts || in->nb_samples != out->nb_samples || !out->metadata) {
            ret = AVERROR_BUG;
            goto done;
        }
        const AVDictionaryEntry *e = NULL;
        while ((e = av_dict_iterate(out->metadata, e)))
            printf("%s %u %d %s=%s\n", av_get_sample_fmt_name(format), mode, n, e->key, e->value);
        av_frame_unref(out);
        av_frame_unref(in);
    }
    ret = 0;
done:
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&graph);
    watch = NULL;
    return ret;
}

int main(void)
{
    av_log_set_callback(statistics);
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); m++) {
        if (run(AV_SAMPLE_FMT_FLT, m, 0) < 0 || run(AV_SAMPLE_FMT_S64P, m, 0) < 0) {
            fprintf(stderr, "astats failed in rounding graph %u\n", m);
            return 1;
        }
    }
    return run(AV_SAMPLE_FMT_S16P, 0, 1) < 0;
}
