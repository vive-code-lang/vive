/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"

static const int lengths[] = { 47, 79, 160, 39, 201, 111, 84, 31, 190, 73 };
enum { FRAMES = sizeof(lengths) / sizeof(*lengths) };

static uint32_t samples(const AVFrame *frame, int ch)
{
    return av_adler32_update(1, frame->extended_data[ch], frame->nb_samples * sizeof(double));
}

static int drain(AVFilterContext *sink, AVFrame *out, int *total, int closed)
{
    int rc;
    while ((rc = av_buffersink_get_frame(sink, out)) >= 0) {
        const AVDictionaryEntry *tag = av_dict_get(out->metadata, "sequence", NULL, 0);
        printf("frame %"PRId64" %d %s %08x %08x\n", out->pts, out->nb_samples,
               tag ? tag->value : "-", samples(out, 0), samples(out, 1));
        *total += out->nb_samples;
        av_frame_unref(out);
    }
    return rc != (closed ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int run(int mode, int held, int compress)
{
    char options[128];
    AVFrame *out = av_frame_alloc(), *in = NULL;
    AVFrame *originals[FRAMES] = { 0 };
    uint32_t sums[FRAMES][2];
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *norm, *sink;
    int provided = 0, received = 0, rc = 1;
    if (!graph || !out || fesetround(mode)) goto done;
    printf("case %d %d %d\n", mode, held, compress);
    graph->nb_threads = 1;
    snprintf(options, sizeof(options),"f=10:g=5:o=.25:n=%d:c=%d:s=%d:r=.13",!compress,compress,compress * 3);
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), NULL,
                                     "sample_fmt=dblp:sample_rate=8000:channel_layout=stereo:time_base=1/8000", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&norm, avfilter_get_by_name("dynaudnorm"), NULL, options, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, graph) < 0 ||
        avfilter_link(src, 0, norm, 0) < 0 || avfilter_link(norm, 0, sink, 0) < 0 ||
        avfilter_graph_config(graph, NULL) < 0)
        goto done;
    for (int i = 0; i < FRAMES; i++) {
        char tag[16];
        in = av_frame_alloc();
        if (!in) goto done;
        in->format = AV_SAMPLE_FMT_DBLP;
        in->sample_rate = 8000;
        av_channel_layout_default(&in->ch_layout, 2);
        in->nb_samples = lengths[i];
        in->pts = 107 + provided + (i >= 4 ? 63 : 0);
        snprintf(tag, sizeof(tag), "%d", i);
        if (av_frame_get_buffer(in, 0) < 0 || av_dict_set(&in->metadata,"sequence",tag,0)<0)
            goto done;
        for (int ch = 0; ch < 2; ch++) {
            for (int j = 0; j < in->nb_samples; j++)
                ((double *)in->extended_data[ch])[j] = ((provided + j) * (13 + 3 * ch) % 113 - 54) / (73.0 + ch);
            sums[i][ch] = samples(in, ch);
        }
        if (held && !(originals[i] = av_frame_clone(in))) goto done;
        if (av_buffersrc_add_frame(src, in) < 0 || drain(sink, out, &received, 0)) goto done;
        provided += lengths[i];
        av_frame_free(&in);
        if (i == 3 || i == 6) {
            int status = avfilter_process_command(norm, i == 3 ? "p" : "g", i == 3 ? ".729" : "3", NULL, 0, 0);
            if (status < 0) goto done;
            printf("command %d %d\n",i,status);
        }
    }
    if (av_buffersrc_add_frame(src, NULL) < 0 || drain(sink, out, &received, 1) || received != provided)
        goto done;
    for (int i = 0; held && i < FRAMES; i++)
        if (sums[i][0] != samples(originals[i], 0) || sums[i][1] != samples(originals[i], 1)) goto done;
    rc = 0;
done:
    if (rc) fprintf(stderr, "dynamic graph mode=%d held=%d compress=%d, %d/%d samples\n",mode,held,compress,received,provided);
    for (int i = 0; i < FRAMES; i++) av_frame_free(&originals[i]);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return rc;
}

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned n = 0; n < sizeof(modes) / sizeof(*modes); n++)
        for (int held = 0; held < 2; held++)
            for (int compress = 0; compress < 2; compress++)
                if (run(modes[n], held, compress)) return 1;
    return 0;
}
