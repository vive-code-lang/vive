/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef __x86_64__
#include <xmmintrin.h>
#endif
#include "libavfilter/avfilter.h"
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "biquad_test_context.h"

static double initial[6];

/* Read the arguments to FFmpeg's verbose tap event before decimal formatting. */
static void log_taps(void *ctx, int level, const char *format, va_list args)
{
    if (!strcmp(format, "a=%f %f %f:b=%f %f %f\n"))
        for (unsigned i = 0; i < 6; ++i)
            initial[i] = va_arg(args, double);
}

static void set_fp(int direction, int flush)
{
    static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    fesetround(modes[direction]);
#if defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    fpcr = (fpcr & ~(UINT64_C(1) << 24)) | ((uint64_t)flush << 24);
    __asm__ volatile("msr fpcr, %0" :: "r"(fpcr));
#elif defined(__x86_64__)
    _mm_setcsr((_mm_getcsr() & ~0x8040u) | (flush ? 0x8040u : 0));
#endif
}

static int emit(const char *name, const char *settings, int rate)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *filter, *sink;
    char input[128];
    graph->nb_threads = 1;
    snprintf(input, sizeof(input), "sample_rate=%d:sample_fmt=dblp:time_base=1/%d:channel_layout=mono", rate, rate);
    int ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "input", input, NULL, graph);
    if (ret >= 0)
        ret = avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), "filter", settings, NULL, graph);
    if (ret >= 0)
        ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph);
    if (ret >= 0) ret = avfilter_link(src, 0, filter, 0);
    if (ret >= 0) ret = avfilter_link(filter, 0, sink, 0);
    if (ret >= 0) ret = avfilter_graph_config(graph, NULL);
    if (ret >= 0) {
        const BiquadsContext *s = filter->priv;
        fwrite(initial, sizeof(initial), 1, stdout);
        fwrite(s->a_double, sizeof(*s->a_double), 3, stdout);
        fwrite(s->b_double, sizeof(*s->b_double), 3, stdout);
        fwrite(s->a_float, sizeof(*s->a_float), 3, stdout);
        fwrite(s->b_float, sizeof(*s->b_float), 3, stdout);
    }
    avfilter_graph_free(&graph);
    return ret;
}

int main(void)
{
    int direction, flush, rate;
    char name[32], settings[512];
    av_log_set_callback(log_taps);
    while (scanf("%d %d %d %31s %511s", &direction, &flush, &rate, name, settings) == 5) {
        set_fp(direction, flush);
        memset(initial, 0, sizeof(initial));
        int ret = emit(name, settings, rate);
        if (ret < 0) {
            char error[AV_ERROR_MAX_STRING_SIZE];
            av_strerror(ret, error, sizeof(error));
            fprintf(stderr, "%s=%s at %d Hz: %s\n", name, settings, rate, error);
            return 1;
        }
    }
    return 0;
}
