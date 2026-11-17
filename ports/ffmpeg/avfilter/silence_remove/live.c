/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Observe the instantiated option, live link reconfiguration, buffer identity
 * and floating-point controls through the registered FFmpeg filter. */
#include <fenv.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"

static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };

static int observe(int kind, int mode)
{
    static const char *opts[] = {
        "start_periods=0:stop_periods=0",
        "start_periods=1:start_threshold=0.5000000298023224:window=0:detection=peak",
        "start_periods=1:start_silence=0.002:start_threshold=0.4:stop_periods=-3:"
        "stop_duration=0.002:stop_threshold=0.4:stop_silence=0.001:window=0:detection=avg:timestamp=copy",
        "start_periods=1:start_duration=0.006:start_threshold=0.2:window=0:detection=avg"
    };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *trim, *sink;
    AVFrame *out = av_frame_alloc(), *inputs[8] = {0};
    int64_t periods;
    int ret = 0;
    graph->nb_threads = 1;
    fesetround(modes[mode]);
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src",
            "time_base=1/1000:sample_rate=1000:sample_fmt=flt:channel_layout=stereo", NULL, graph)) < 0 ||
        (ret = avfilter_graph_create_filter(&trim, avfilter_get_by_name("silenceremove"), "trim", opts[kind], NULL, graph)) < 0 ||
        (ret = av_opt_get_int(trim->priv, "stop_periods", 0, &periods)) < 0 ||
        (ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph)) < 0 ||
        (ret = avfilter_link(src, 0, trim, 0)) < 0 || (ret = avfilter_link(trim, 0, sink, 0)) < 0 ||
        (ret = avfilter_graph_config(graph, NULL)) < 0)
        goto done;
    printf("case %d %d stop_periods=%"PRId64"\n", kind, mode, periods);
    for (int n = 0; n <= 8; n++) {
        fesetround(modes[(mode + n) % 4]);
        if (n < 8) {
            AVFrame *in = inputs[n] = av_frame_alloc();
            in->format = AV_SAMPLE_FMT_FLT;
            in->sample_rate = 1000;
            in->nb_samples = 3 + n % 3;
            in->pts = 1234 + 15 * n;
            av_channel_layout_default(&in->ch_layout, 2);
            if (kind == 3 && n == 1 &&
                ((ret = trim->input_pads[0].config_props(trim->inputs[0])) < 0 ||
                 (ret = trim->output_pads[0].config_props(trim->outputs[0])) < 0))
                goto done;
            if ((ret = av_frame_get_buffer(in, 0)) < 0)
                goto done;
            for (int i = 0; i < in->nb_samples * 2; i++) {
                uint32_t value = 0x3f000001;
                if (kind != 3 && (n + i / 2) % 4 == 0)
                    value = 0;
                if (n >= 5 && i % 5 == 1)
                    value = 0x3f000200;
                ((float *)in->data[0])[i] = av_int2float(value);
            }
            if ((ret = av_buffersrc_write_frame(src, in)) < 0)
                goto done;
        } else if ((ret = av_buffersrc_close(src, 2000, 0)) < 0) {
            goto done;
        }
        while ((ret = av_buffersink_get_frame(sink, out)) >= 0) {
            int shared = -1;
            for (int j = 0; j < 8 && inputs[j]; j++)
                if (inputs[j]->data[0] == out->data[0])
                    shared = j;
            printf("frame %"PRId64" %d %d", out->pts, out->nb_samples, shared);
            for (int i = 0; i < out->nb_samples * 2; i++)
                printf(" %08"PRIx32, av_float2int(((const float *)out->data[0])[i]));
            puts("");
            av_frame_unref(out);
        }
        if (ret != (n == 8 ? AVERROR_EOF : AVERROR(EAGAIN)))
            goto done;
        ret = 0;
    }
done:
    for (int i = 0; i < 8; i++)
        av_frame_free(&inputs[i]);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    if (ret < 0)
        fprintf(stderr, "%s\n", av_err2str(ret));
    return ret < 0;
}

int main(void)
{
    int saved = fegetround();
    for (int kind = 0; kind < 4; kind++)
        for (int mode = 0; mode < 4; mode++)
            if (observe(kind, mode))
                return 1;
    fesetround(saved);
    return 0;
}
