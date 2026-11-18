/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/opt.h"

static double sample(int i, int ch)
{
    int x = (i + ch * 37) % 61;
    if ((i + ch * 13) % 101 < 6) return .6875;
    if ((i + ch * 7) % 47 == 14) return ch ? -1.75 : 1.5;
    return (x <= 30 ? x - 15 : 46 - x) * .03125;
}

/* Observe both channel planes, frame boundaries and the reconstructed clock. */
static int drain(AVFilterContext *sink, AVFrame *out, int eof, unsigned graph, unsigned *frames)
{
    for (;;) {
        int rc = av_buffersink_get_frame(sink, out);
        if (rc < 0)
            return rc == (eof ? AVERROR_EOF : AVERROR(EAGAIN)) ? 0 : rc;
        uint32_t header[] = {graph, (*frames)++, out->nb_samples, out->sample_rate};
        if (out->format != AV_SAMPLE_FMT_DBLP || out->ch_layout.nb_channels != 2 ||
            av_dict_get(out->metadata, "fixture-input", NULL, 0) || fwrite(header, sizeof(header), 1, stdout) != 1 ||
            fwrite(&out->pts, sizeof(out->pts), 1, stdout) != 1)
            return AVERROR_BUG;
        for (int ch = 0; ch < 2; ch++)
            if (fwrite(out->extended_data[ch], sizeof(double), out->nb_samples, stdout) != out->nb_samples)
                return AVERROR_BUG;
        av_frame_unref(out);
    }
}

static int graph_case(unsigned id, const char *name, unsigned method, unsigned clock, unsigned timeline)
{
    static const int sizes[] = {61, 1, 113, 32, 7, 146, 29};
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *filter, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    char options[80];
    unsigned frames = 0;
    int base = 0, rc = AVERROR_BUG;
    g->nb_threads = 1;
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "in",
                "time_base=1/2000:sample_rate=4000:sample_fmt=dblp:channel_layout=stereo", NULL, g) < 0)
        goto done;
    filter = avfilter_graph_alloc_filter(g, avfilter_get_by_name(name), "restore");
    if (timeline && av_opt_set(filter, "enable", "between(n,1,2)", 0) < 0)
        goto done;
    snprintf(options, sizeof(options), "window=25:overlap=%u:arorder=7:threshold=2:method=%u",
             clock == 1 ? 51 : 75, method);
    if (avfilter_init_str(filter, options) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g) < 0 ||
        avfilter_link(src, 0, filter, 0) < 0 || avfilter_link(filter, 0, sink, 0) < 0 || avfilter_graph_config(g, NULL) < 0)
        goto done;
    for (unsigned k = 0; k < sizeof(sizes) / sizeof(sizes[0]); k++) {
        int held = k % 2 == 0;
        in->sample_rate = 4000;
        in->format = AV_SAMPLE_FMT_DBLP;
        in->nb_samples = sizes[k];
        in->pts = -151 + base / 2;
        if (clock == 1) in->pts = k == 0 || k == 3 ? AV_NOPTS_VALUE : 193 - 76 * (int64_t)k;
        if (clock == 2) in->pts = AV_NOPTS_VALUE;
        av_channel_layout_default(&in->ch_layout, 2);
        if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata, "fixture-input", "owned", 0) < 0)
            goto done;
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < sizes[k]; i++)
                ((double *)in->extended_data[ch])[i] = sample(base + i, ch);
        if (av_buffersrc_add_frame_flags(src, in, held ? AV_BUFFERSRC_FLAG_KEEP_REF : 0) < 0 ||
            drain(sink, out, 0, id, &frames) < 0)
            goto done;
        if (held) {
            for (int ch = 0; ch < 2; ch++)
                for (int i = 0; i < sizes[k]; i++)
                    if (((double *)in->extended_data[ch])[i] != sample(base + i, ch))
                        goto done;
        } else if (in->data[0]) {
            goto done;
        }
        av_frame_unref(in);
        base += sizes[k];
    }
    if (av_buffersrc_close(src, 799, 0) < 0 || drain(sink, out, 1, id, &frames) < 0 || !frames)
        goto done;
    rc = 0;
done:
    if (rc) fprintf(stderr, "%s graph %u failed after %u frames\n", name, id, frames);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&g);
    return rc != 0;
}

int main(void)
{
    static const int modes[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    unsigned id = 0;
    av_log_set_level(AV_LOG_ERROR);
    for (int r = 0; r < 4; r++) {
        if (fesetround(modes[r])) return 1;
        for (int filter = 0; filter < 2; filter++)
            for (unsigned method = 0; method < 2; method++)
                for (unsigned clock = 0; clock < 3; clock++)
                    for (unsigned timeline = 0; timeline < 2; timeline++)
                        if (graph_case(id++, filter ? "adeclip" : "adeclick", method, clock, timeline))
                            return 1;
    }
    return 0;
}
