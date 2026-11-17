/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/common.h"
#include "libavutil/dict.h"
#include "libavutil/cpu.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"

static const enum AVPixelFormat formats[] = {
    AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY9, AV_PIX_FMT_GRAY10, AV_PIX_FMT_GRAY12, AV_PIX_FMT_GRAY14, AV_PIX_FMT_GRAY16,
#define YUV(s) AV_PIX_FMT_YUV420##s, AV_PIX_FMT_YUV422##s, AV_PIX_FMT_YUV444##s
#define YUVA(s) AV_PIX_FMT_YUVA420##s, AV_PIX_FMT_YUVA422##s, AV_PIX_FMT_YUVA444##s
    YUV(P), YUVA(P), YUV(P9), YUVA(P9), YUV(P10), YUVA(P10), YUV(P12), YUV(P14), YUV(P16), YUVA(P16),
    AV_PIX_FMT_YUV440P, AV_PIX_FMT_YUV411P, AV_PIX_FMT_YUV410P,
    AV_PIX_FMT_YUVJ411P, AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUVJ440P, AV_PIX_FMT_YUVJ444P,
    AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRP9, AV_PIX_FMT_GBRP10, AV_PIX_FMT_GBRP12, AV_PIX_FMT_GBRP14, AV_PIX_FMT_GBRP16,
    AV_PIX_FMT_GBRAP, AV_PIX_FMT_GBRAP10, AV_PIX_FMT_GBRAP12, AV_PIX_FMT_GBRAP16,
};

static void observe_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (strstr(fmt, " average:") || strstr(fmt, "not matching timebases") ||
        strstr(fmt, "Width and height of input"))
        vprintf(fmt, args);
}

static void require(int rc)
{
    if (rc < 0) {
        char msg[128];
        av_strerror(rc, msg, sizeof(msg));
        fprintf(stderr, "%s\n", msg);
        exit(1);
    }
}

static AVFrame *input(enum AVPixelFormat fmt, int input, int t, int width, int height)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    AVFrame *f = av_frame_alloc();
    f->width = width;
    f->height = height;
    f->format = fmt;
    f->sample_aspect_ratio = (AVRational){7, 5};
    require(av_frame_get_buffer(f, 64));
    /* Narrow x86 MSAD vector loads observe FFmpeg's row padding. */
    for (int i = 0; i < AV_NUM_DATA_POINTERS && f->buf[i]; i++)
        memset(f->buf[i]->data, 71 + 37*input + 3*t, f->buf[i]->size);
    for (int p = 0; p < d->nb_components; p++) {
        int depth = d->comp[p].depth, peak = (1 << depth) - 1;
        int sub = p == 1 || p == 2;
        int h = AV_CEIL_RSHIFT(f->height, sub ? d->log2_chroma_h : 0);
        int w = AV_CEIL_RSHIFT(f->width, sub ? d->log2_chroma_w : 0);
        if ((p + t + input) & 1) {
            f->data[p] += (h - 1) * f->linesize[p];
            f->linesize[p] = -f->linesize[p];
        }
        for (int y = 0; y < h; y++) {
            uint8_t *dst = f->data[p] + y * f->linesize[p];
            for (int x = 0; x < w; x++) {
                int value = (t*97 + p*119 + x*571 + y*359) & peak;
                if (input && (x + y + t) % (p+2) != 0)
                    value ^= peak;
                if (depth > 8) AV_WN16(dst + 2*x, value);
                else dst[x] = value;
            }
        }
    }
    av_dict_set(&f->metadata, "existing", "retain", 0);
    return f;
}

typedef struct Scenario {
    const char *name, *options;
    int ref_start, ref_count, other_timebase, mismatch;
    int width, height;
} Scenario;

static void graph(const char *name, enum AVPixelFormat fmt, Scenario scenario)
{
    const char *format = av_get_pix_fmt_name(fmt);
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src[2], *filter, *sink;
    AVFrame *original[5] = {0};
    g->nb_threads = 4;
    int width = scenario.width ? scenario.width : 37;
    int height = scenario.height ? scenario.height : 13;
    printf("%s %s %s\n", name, format, scenario.name);
    for (int i = 0; i < 2; i++) {
        char args[256];
        snprintf(args, sizeof(args), "video_size=%dx%d:pix_fmt=%d:time_base=1/%d:pixel_aspect=7/5:frame_rate=25/1",
                 width + (i && scenario.mismatch), height, fmt, i && scenario.other_timebase ? 50 : 25);
        require(avfilter_graph_create_filter(&src[i], avfilter_get_by_name("buffer"),
                                              i ? "reference" : "main", args, NULL, g));
    }
    require(avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), name, scenario.options, NULL, g));
    require(avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, g));
    require(avfilter_link(src[0], 0, filter, 0));
    require(avfilter_link(src[1], 0, filter, 1));
    require(avfilter_link(filter, 0, sink, 0));
    int rc = avfilter_graph_config(g, NULL);
    if (scenario.mismatch) {
        printf("config=%d\n", rc);
        if (rc != AVERROR(EINVAL)) exit(1);
        avfilter_graph_free(&g);
        return;
    }
    require(rc);
    AVRational q = av_buffersink_get_time_base(sink);
    printf("output=%dx%d tb=%d/%d\n", av_buffersink_get_w(sink), av_buffersink_get_h(sink), q.num, q.den);
    for (int i = 0; i < 2; i++) {
        int n = i ? scenario.ref_count : 5;
        int scale = i && scenario.other_timebase ? 2 : 1;
        for (int t = 0; t < n; t++) {
            AVFrame *f = input(fmt, i, t, width, height);
            f->pts = ((i ? scenario.ref_start : 0) + t) * scale;
            f->duration = scale;
            if (!i) original[t] = av_frame_clone(f);
            require(av_buffersrc_add_frame_flags(src[i], f, 0));
            av_frame_free(&f);
        }
        require(av_buffersrc_close(src[i], (n + (i ? scenario.ref_start : 0)) * scale, 0));
    }
    AVFrame *frame = av_frame_alloc();
    int outputs = 0;
    while ((rc = av_buffersink_get_frame(sink, frame)) >= 0) {
        int t = av_rescale_q(frame->pts, q, (AVRational){1,25});
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
        if (t < 0 || t >= 5) exit(1);
        for (int p = 0; p < d->nb_components; p++) {
            if (frame->data[p] != original[t]->data[p] || frame->linesize[p] != original[t]->linesize[p])
                exit(1);
        }
        printf("pts=%"PRId64" duration=%"PRId64" sar=%d/%d", frame->pts, frame->duration,
               frame->sample_aspect_ratio.num, frame->sample_aspect_ratio.den);
        const AVDictionaryEntry *entry = NULL;
        while ((entry = av_dict_iterate(frame->metadata, entry)))
            printf(" %s=%s", entry->key, entry->value);
        puts("");
        outputs++;
        av_frame_unref(frame);
    }
    if (rc != AVERROR_EOF || (!outputs && scenario.ref_count)) exit(1);
    printf("end=%d frames=%d\n", rc, outputs);
    av_frame_free(&frame);
    for (int t = 0; t < 5; t++) av_frame_free(&original[t]);
    avfilter_graph_free(&g);
}

int main(void)
{
    static const Scenario cases[] = {
        {"all", NULL, 0, 5}, {"late reference", NULL, 2, 2}, {"early pass", "eof_action=pass", 0, 2},
        {"endall", "eof_action=endall", 0, 2}, {"shortest", "shortest=1", 0, 2},
        {"repeatlast", "repeatlast=0", 0, 2}, {"empty reference", "eof_action=pass", 0, 0},
        {"disabled", "enable=0", 0, 5}, {"timeline", "enable=between(t,0.04,0.12)", 0, 5},
        {"timebase", NULL, 0, 5, 1}, {"nearest", "ts_sync_mode=nearest", 1, 3, 1},
        {"mismatch", NULL, 0, 0, 0, 1},
    };
    av_log_set_callback(observe_log);
    for (int m = 0; m < 2; m++) {
        const char *name = m ? "msad" : "identity";
        for (int i = 0; i < FF_ARRAY_ELEMS(formats); i++)
            graph(name, formats[i], cases[0]);
        for (int i = 1; i < FF_ARRAY_ELEMS(cases); i++)
            graph(name, AV_PIX_FMT_YUVA420P10, cases[i]);
    }
    const int available = av_get_cpu_flags();
    const int cpu[] = {0, AV_CPU_FLAG_SSE2, AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_AVX2, available};
    for (int i = 0; i < FF_ARRAY_ELEMS(cpu); i++) {
        av_force_cpu_flags(available & cpu[i]);
        for (int f = 0; f < 2; f++) {
            enum AVPixelFormat fmt = f ? AV_PIX_FMT_GRAY10 : AV_PIX_FMT_GRAY8;
            graph("msad", fmt, (Scenario){"tiny", NULL, 0, 5, 0, 0, 7, 1});
            graph("msad", fmt, (Scenario){"vector-width", NULL, 0, 5, 0, 0, 64, 3});
            graph("msad", fmt, (Scenario){"multiple-vectors", NULL, 0, 5, 0, 0, 167, 9});
        }
    }
    return 0;
}
