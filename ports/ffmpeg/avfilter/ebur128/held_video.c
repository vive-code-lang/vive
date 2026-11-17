/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"

typedef struct Observer {
    AVFrame *held;
    uint32_t original;
    int pictures, samples;
} Observer;

static uint32_t image(const AVFrame *frame)
{
    uint32_t sum = 1;
    for (int y = 0; y < frame->height; ++y)
        sum = av_adler32_update(sum, frame->data[0] + (size_t)y * frame->linesize[0], 3 * frame->width);
    return sum;
}

static int read_outputs(AVFilterContext *sinks[2], AVFrame *out, Observer *e, int finished)
{
    for (;;) {
        int progress = 0, closed = 0;
        for (int side = 0; side < 2; side++) {
            int ret = av_buffersink_get_frame(sinks[side], out);
            if (ret == AVERROR_EOF) { closed++; continue; }
            if (ret == AVERROR(EAGAIN)) continue;
            if (ret < 0) return ret;
            progress++;
            if (side) {
                e->samples += out->nb_samples;
            } else {
                uint32_t pixel_sum = image(out);
                printf("picture %"PRId64" %"PRId64" %08x\n", out->pts, out->duration, pixel_sum);
                if (!e->held) {
                    e->held = av_frame_clone(out);
                    if (!e->held) return AVERROR(ENOMEM);
                    e->original = pixel_sum;
                } else if (e->held->data[0] == out->data[0] || image(e->held) != e->original) {
                    return AVERROR_INVALIDDATA;
                }
                e->pictures++;
            }
            av_frame_unref(out);
        }
        if (!progress)
            return !finished || closed == 2 ? 0 : AVERROR(EAGAIN);
    }
}

static int run(int mode)
{
    static const int chunks[] = {189, 591, 808, 207, 1673, 501};
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *meter, *sinks[2];
    AVFrame *in = NULL, *out = av_frame_alloc();
    Observer seen = { 0 };
    int n = 0, rc = 1;
    if (!graph || !out || fesetround(mode)) goto done;
    graph->nb_threads = 1;
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), NULL,
                                     "sample_fmt=dbl:sample_rate=8000:channel_layout=mono:time_base=1/8000", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&meter, avfilter_get_by_name("ebur128"), NULL,
                                     "video=1:size=669x489:meter=17:gauge=m:scale=LU:target=-9:framelog=quiet", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sinks[0], avfilter_get_by_name("buffersink"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sinks[1], avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_link(src,0,meter,0) < 0 || avfilter_link(meter,0,sinks[0],0) < 0 ||
        avfilter_link(meter,1,sinks[1],0) < 0 || avfilter_graph_config(graph,NULL) < 0)
        goto done;
    for (size_t k = 0; k < sizeof(chunks)/sizeof(*chunks); k++) {
        if (!(in = av_frame_alloc())) goto done;
        in->format = AV_SAMPLE_FMT_DBL;
        in->sample_rate = 8000;
        av_channel_layout_default(&in->ch_layout,1);
        in->nb_samples = chunks[k];
        in->pts = 913 + n + (k >= 3 ? 77 : 0);
        if (av_frame_get_buffer(in,0) < 0) goto done;
        for (int j = 0; j < in->nb_samples; j++)
            ((double *)in->data[0])[j] = (((n + j) * 17) % 141 - 67) / 88.0;
        if (av_buffersrc_add_frame(src,in) < 0 || read_outputs(sinks,out,&seen,0) < 0) goto done;
        n += chunks[k];
        av_frame_free(&in);
    }
    if (av_buffersrc_add_frame(src,NULL) < 0 || read_outputs(sinks,out,&seen,1) < 0 ||
        seen.samples != n || seen.pictures != n / 800)
        goto done;
    rc = 0;
done:
    if (rc) fprintf(stderr,"held EBU meter mode %d, %d pictures, %d/%d samples\n",mode,seen.pictures,seen.samples,n);
    av_frame_free(&seen.held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return rc;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    av_log_set_level(AV_LOG_ERROR);
    for (size_t i = 0; i < sizeof(modes)/sizeof(*modes); i++)
        if (run(modes[i])) return 1;
    return 0;
}
