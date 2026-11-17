/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/samplefmt.h"

static void check(int ret)
{
    if (ret < 0) {
        fprintf(stderr, "%s\n", av_err2str(ret));
        exit(1);
    }
}

static void show(const AVFrame *f, int reused)
{
    printf("%d/%lld/%d/%s ", f->nb_samples, (long long)f->pts, reused,
           av_dict_get(f->metadata, "echo", NULL, 0) ? "tag" : "-");
    for (int ch = 0; ch < f->ch_layout.nb_channels; ch++)
        fwrite(f->extended_data[ch], av_get_bytes_per_sample(f->format), f->nb_samples, stdout);
    putchar('\n');
}

int main(int argc, char **argv)
{
    static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    if (fesetround(rounding[atoi(argv[4])]))
        return 1;
    const char *format = argv[1];
    int frames = atoi(argv[2]), channels = atoi(argv[3]), actual_frames = 0;
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *echo, *sink;
    AVChannelLayout layout;
    char spec[200], name[80];
    av_channel_layout_default(&layout, channels);
    check(av_channel_layout_describe(&layout, name, sizeof(name)));
    snprintf(spec, sizeof(spec), "sample_fmt=%s:sample_rate=8000:time_base=1/16000:channel_layout=%s", format, name);
    g->nb_threads = 1;
    avfilter_graph_set_auto_convert(g, AVFILTER_AUTO_CONVERT_NONE);
    check(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "source", spec, NULL, g));
    check(avfilter_graph_create_filter(&echo, avfilter_get_by_name("aecho"), "echo", "0.43:0.91:0.125|3.25:0.875|0.37", NULL, g));
    check(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, g));
    check(avfilter_link(src, 0, echo, 0));
    check(avfilter_link(echo, 0, sink, 0));
    check(avfilter_graph_config(g, NULL));

    AVFrame *out = av_frame_alloc();
    for (int i = 0; i < frames; i++) {
        AVFrame *in = av_frame_alloc();
        in->format = av_get_sample_fmt(format);
        in->sample_rate = 8000;
        in->nb_samples = 11;
        in->pts = i ? 23 + 47 * i : AV_NOPTS_VALUE;
        check(av_channel_layout_copy(&in->ch_layout, &layout));
        check(av_frame_get_buffer(in, 0));
        check(av_dict_set(&in->metadata, "echo", "copied", 0));
        for (int ch = 0; ch < channels; ch++)
            if (fread(in->extended_data[ch], av_get_bytes_per_sample(in->format), 11, stdin) != 11)
                return 1;
        uintptr_t source = (uintptr_t)in->data[0];
        int shared = i % 2;
        check(av_buffersrc_add_frame_flags(src, in, shared ? AV_BUFFERSRC_FLAG_KEEP_REF : 0));
        feclearexcept(FE_ALL_EXCEPT);
        check(av_buffersink_get_frame(sink, out));
        printf("fp %d/%d ", fegetround(), fetestexcept(FE_ALL_EXCEPT));
        int reused = source == (uintptr_t)out->data[0];
        if (reused == shared)
            return 1;
        show(out, reused);
        if (shared)
            show(in, -1);
        av_frame_unref(out);
        av_frame_free(&in);
    }
    check(av_buffersrc_add_frame_flags(src, NULL, 0));
    int ret;
    while ((ret = av_buffersink_get_frame(sink, out)) >= 0) {
        show(out, 0);
        actual_frames++;
        av_frame_unref(out);
    }
    av_frame_free(&out);
    av_channel_layout_uninit(&layout);
    avfilter_graph_free(&g);
    return ret == AVERROR_EOF && actual_frames == 1 ? 0 : 1;
}
