/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/opt.h"

extern const FFFilter ff_af_acrossover;

static int graph_case(int mode, int order, enum AVSampleFormat format, int cancel)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *filter, *sink[3];
    AVFrame *input = av_frame_alloc(), *out = av_frame_alloc();
    const int count[] = {1, 17, 39};
    const int width = av_get_bytes_per_sample(format);
    const char *fmt = av_get_sample_fmt_name(format);
    char args[120];
    uint8_t *split = NULL, *gain = NULL;
    int ret = 1;

    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_rate=44101:time_base=1/44101:sample_fmt=%s:channel_layout=stereo", fmt);
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "in", args, NULL, graph) < 0)
        goto done;
    snprintf(args, sizeof(args), "split=537.25|1731:gain=-3.1dB|1.3|-0.79:level=.81:order=%d", order);
    if (avfilter_graph_create_filter(&filter, avfilter_get_by_name("acrossover"), "bank", args, NULL, graph) < 0 ||
        filter->nb_outputs != 3 || avfilter_link(src, 0, filter, 0) < 0 ||
        av_opt_get(filter->priv, "split", 0, &split) < 0 ||
        av_opt_get(filter->priv, "gain", 0, &gain) < 0 ||
        strcmp((char *)split, "537.25") || strcmp((char *)gain, "-3.1dB"))
        goto done;
    for (int i = 0; i < 3; i++) {
        snprintf(args, sizeof(args), "out%d", i);
        if (strcmp(avfilter_pad_get_name(filter->output_pads, i), args) ||
            avfilter_graph_create_filter(&sink[i], avfilter_get_by_name("abuffersink"), args, NULL, NULL, graph) < 0 ||
            avfilter_link(filter, i, sink[i], 0) < 0)
            goto done;
    }
    if (avfilter_graph_config(graph, NULL) < 0)
        goto done;
    if (cancel) {
        if (ff_af_acrossover.activate(filter) != FFERROR_NOT_READY)
            goto done;
        ff_inlink_request_frame(filter->outputs[2]);
        if (ff_af_acrossover.activate(filter) != 0 || !ff_outlink_frame_wanted(src->outputs[0]))
            goto done;
        ff_inlink_set_status(filter->outputs[1], AVERROR_EXIT);
        if (ff_af_acrossover.activate(filter) != 0 || ff_outlink_get_status(src->outputs[0]) != AVERROR_EXIT)
            goto done;
        ret = 0;
        goto done;
    }
    for (int n = 0; n < 3; n++) {
        input->format = format;
        input->sample_rate = 44101;
        input->nb_samples = count[n];
        input->pts = 1227 + 89 * n;
        av_channel_layout_default(&input->ch_layout, 2);
        if (av_frame_get_buffer(input, 0) < 0 || av_dict_set(&input->metadata, "witness", "held", 0) < 0)
            goto done;
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < count[n]; i++) {
                double value = ((i * 11 + 23 * n + ch) % 35 - 17) * .0625;
                if (width == 4) ((float *)input->data[ch])[i] = value;
                else            ((double *)input->data[ch])[i] = value;
            }
        if (av_buffersrc_write_frame(src, input) < 0)
            goto done;
        for (int j = 0; j < 3; j++) {
            int band = (j + n) % 3;
            if (av_buffersink_get_frame(sink[band], out) < 0)
                goto done;
            uint32_t row[] = {mode, order, width, n, band, out->nb_samples};
            if (out->pts != input->pts || out->nb_samples != count[n] || out->format != format ||
                out->ch_layout.nb_channels != 2 || av_dict_get(out->metadata, "witness", NULL, 0) ||
                fwrite(row, sizeof(row), 1, stdout) != 1)
                goto done;
            for (int ch = 0; ch < 2; ch++)
                if (input->extended_data[ch] == out->extended_data[ch] ||
                    fwrite(out->extended_data[ch], width, count[n], stdout) != count[n])
                    goto done;
            av_frame_unref(out);
        }
        av_frame_unref(input);
    }
    if (av_buffersrc_close(src, 1521, 0) < 0)
        goto done;
    for (int i = 0; i < 3; i++)
        if (av_buffersink_get_frame(sink[i], out) != AVERROR_EOF)
            goto done;
    ret = 0;
done:
    if (ret) fprintf(stderr, "crossover graph failed for round=%d, order=%d, format=%s\n", mode, order, fmt);
    av_free(split);
    av_free(gain);
    av_frame_free(&out);
    av_frame_free(&input);
    avfilter_graph_free(&graph);
    return ret;
}

int main(void)
{
    static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (int m = 0; m < 4; m++) {
        if (fesetround(modes[m]) || graph_case(m, 1, AV_SAMPLE_FMT_FLTP, 1)) return 1;
        for (int order = 0; order < 10; order++)
            if (graph_case(m, order, AV_SAMPLE_FMT_FLTP, 0) || graph_case(m, order, AV_SAMPLE_FMT_DBLP, 0))
                return 1;
    }
    return 0;
}
