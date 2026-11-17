/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/error.h"

static double sample(unsigned i, int ch)
{
    uint32_t n = i * UINT32_C(2654435761) + ch * UINT32_C(2246822519);
    return ((int)(n >> 9) - 4194304) * 0x1p-26 + ((i + 5 * ch) % 113 == 17 ? .5625 : 0.);
}
static int drain(AVFilterContext *sink, AVFrame *out)
{
    int status;
    while ((status = av_buffersink_get_frame(sink, out)) >= 0) {
        const AVDictionaryEntry *mark = av_dict_get(out->metadata, "wavelet", NULL, 0);
        fprintf(stderr, "out %" PRId64 " %" PRId64 " %d %s\n", out->pts, out->duration,
                out->nb_samples, mark ? mark->value : "-");
        for (int ch = 0; ch < out->ch_layout.nb_channels; ++ch)
            if (fwrite(out->extended_data[ch], sizeof(double), out->nb_samples, stdout) != out->nb_samples)
                return AVERROR(EIO);
        av_frame_unref(out);
    }
    return status;
}
static int run(void)
{
    const int chunks[] = {123, 719, 173, 811, 557};
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    AVFrame *in = NULL, *held = NULL, *out = av_frame_alloc();
    int pos = 0, ret = 1;
    if (!graph || !out) goto done;
    graph->nb_threads = 1;
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in",
            "sample_rate=32000:time_base=1/32000:sample_fmt=dblp:channel_layout=stereo", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name("afwtdn"), "wavelet",
            "samples=523:wavet=rbior68:levels=4:sigma=.037:softness=2.1:percent=81", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, graph) < 0 ||
        avfilter_link(source, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0)
        goto done;
    for (unsigned k = 0; k < sizeof(chunks)/sizeof(chunks[0]); ++k) {
        int count = chunks[k];
        char tag[20];
        if (k == 2 && avfilter_graph_send_command(graph, "wavelet", "profile", "1", NULL, 0, 0) < 0) goto done;
        if (k == 3 && avfilter_graph_send_command(graph, "wavelet", "percent", "29", NULL, 0, 0) < 0) goto done;
        in = av_frame_alloc();
        if (!in) goto done;
        in->format = AV_SAMPLE_FMT_DBLP;
        in->sample_rate = 32000;
        in->nb_samples = count;
        in->pts = 211 + pos;
        av_channel_layout_default(&in->ch_layout, 2);
        snprintf(tag, sizeof(tag), "chunk%u", k);
        if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata, "wavelet", tag, 0) < 0) goto done;
        for (int ch = 0; ch < 2; ++ch)
            for (int i = 0; i < count; ++i)
                ((double *)in->extended_data[ch])[i] = sample(pos + i, ch);
        if (!(held = av_frame_clone(in)) || av_buffersrc_add_frame(source, in) < 0) goto done;
        av_frame_free(&in);
        if (drain(sink, out) != AVERROR(EAGAIN)) goto done;
        for (int ch = 0; ch < 2; ++ch)
            for (int i = 0; i < count; ++i)
                if (((double *)held->extended_data[ch])[i] != sample(pos+i,ch)) goto done;
        av_frame_free(&held);
        pos += count;
    }
    if (avfilter_graph_send_command(graph, "wavelet", "sigma", "2", NULL, 0, 0) >= 0 ||
        av_buffersrc_close(source, 211 + pos, 0) < 0 || drain(sink, out) != AVERROR_EOF ||
        drain(sink, out) != AVERROR_EOF) goto done;
    ret = 0;
done:
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return ret;
}
int main(int argc, char **argv)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    if (argc != 2) return 2;
    av_log_set_level(AV_LOG_QUIET);
    if (fesetround(modes[atoi(argv[1])])) return 1;
    return run();
}
