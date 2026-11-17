/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Seed long-running filter state without decoding billions of PCM samples. */
#include <fenv.h>
#include <stdio.h>
#include "libavfilter/filters.h"
#include "libavutil/log.h"

extern const FFFilter ff_af_volumedetect;

static void write_line(void *ctx, int level, const char *format, va_list args)
{
    if (level == AV_LOG_INFO)
        vprintf(format, args);
}

static int report_populations(void)
{
    for (unsigned i = 0; i < 8; i++) {
        AVFilterGraph *graph = avfilter_graph_alloc();
        AVFilterContext *filter = avfilter_graph_alloc_filter(graph, &ff_af_volumedetect.p, "level");
        uint64_t *histogram = filter->priv;
        if (avfilter_init_str(filter, NULL) < 0)
            return 1;
        if (i) {
            histogram[0] = 1;
            histogram[123] = i * 47 + 15;
            histogram[32767] = 3;
            histogram[65535] = 10;
            histogram[32768] = i > 2 ? (UINT64_C(1) << (32 + i)) + 433 : i * 819;
            histogram[31768] = i * 17;
        }
        avfilter_graph_free(&graph);
    }
    return 0;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    av_log_set_callback(write_line);
    for (unsigned i = 0; i < sizeof(modes) / sizeof(modes[0]); i++)
        if (fesetround(modes[i]) || report_populations())
            return 1;
    return 0;
}
