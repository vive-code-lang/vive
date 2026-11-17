/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe live frame ownership, window rounding and complete reports while a
 * libavfilter caller changes the floating environment across filter callbacks. */
#include <fenv.h>
#include <stdio.h>
#include <string.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/error.h"
#include "libavutil/log.h"

static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };

static void log_meter(void *ctx, int level, const char *fmt, va_list args)
{
    if (level == AV_LOG_INFO && (!strncmp(fmt, "Channel ", 8) ||
                                !strncmp(fmt, "Overall DR", 10) ||
                                !strncmp(fmt, "No data", 7)))
        vprintf(fmt, args);
}

static int observe(int setup, int varying, int tail)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *meter, *sink;
    AVFrame *out = av_frame_alloc();
    const int frames = 6;
    const uint32_t halfway[] = { 0x3f000100, 0x3efffe00, 0x3ec00100, 0xbf000300, 0x3c888888 };
    int64_t pts = 12345;
    int ret = 0;
    graph->nb_threads = 1;
    fesetround(modes[setup]);
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "source",
            "time_base=1/1000:sample_rate=1000:sample_fmt=fltp:channel_layout=stereo", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&meter, avfilter_get_by_name("drmeter"), "dr",
                                            "length=.0125", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink",
                                            NULL, NULL, graph)) < 0 ||
        (ret = avfilter_link(src, 0, meter, 0)) < 0 || (ret = avfilter_link(meter, 0, sink, 0)) < 0 ||
        (ret = avfilter_graph_config(graph, NULL)) < 0)
        goto done;
    for (int n = 0; n < frames; n++) {
        AVFrame *in = av_frame_alloc();
        in->sample_rate = 1000;
        in->format = AV_SAMPLE_FMT_FLTP;
        av_channel_layout_default(&in->ch_layout, 2);
        in->nb_samples = 26 + (n == frames - 1 ? tail : 0);
        in->pts = pts;
        if ((ret = av_frame_get_buffer(in, 0)) < 0) {
            av_frame_free(&in);
            goto done;
        }
        uint8_t *original = in->extended_data[0];
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < in->nb_samples; i++) {
                uint32_t bits = halfway[((i + 2 * n) / 6 + ch) % 5];
                memcpy(in->extended_data[ch] + sizeof(bits) * i, &bits, sizeof(bits));
            }
        if (varying)
            fesetround(modes[(setup + n) % 4]);
        ret = av_buffersrc_write_frame(src, in);
        if (ret >= 0)
            ret = av_buffersink_get_frame(sink, out);
        if (ret >= 0 && (out->pts != pts || out->nb_samples != in->nb_samples ||
                         out->extended_data[0] != original || out->extended_data[1] != in->extended_data[1]))
            ret = AVERROR_BUG;
        pts += in->nb_samples;
        av_frame_free(&in);
        av_frame_unref(out);
        if (ret < 0)
            goto done;
    }
done:
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    if (ret < 0)
        fprintf(stderr, "%s\n", av_err2str(ret));
    return ret < 0;
}

int main(void)
{
    int saved = fegetround();
    av_log_set_callback(log_meter);
    for (int setup = 0; setup < 4; setup++)
        for (int varying = 0; varying <= 1; varying++)
            for (int tail = 0; tail <= 1; tail++) {
                printf("mode=%d varying=%d tail=%d\n", setup, varying, tail);
                if (observe(setup, varying, tail))
                    return 1;
            }
    fesetround(saved);
    return 0;
}
