/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"

static void observe_log(void *ctx, int level, const char *format, va_list args)
{
    if (!strncmp(format, "SSIM%s", 6) || !strncmp(format, "master and reference", 20) ||
        !strncmp(format, "not matching timebases", 22) || !strncmp(format, "Width and height", 16) ||
        !strncmp(format, "Could not open stats file", 25))
        vfprintf(stdout, format, args);
}

static AVFrame *picture(enum AVPixelFormat fmt, int width, int height, int n, int ref)
{
    AVFrame *f = av_frame_alloc();
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    int mask = (1 << desc->comp[0].depth) - 1;
    assert(f);
    f->format = fmt;
    f->width = width;
    f->height = height;
    f->pts = ref ? 2 * n : n;
    f->duration = ref ? 2 : 1;
    f->color_range = ref ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    assert(av_frame_get_buffer(f, 32) >= 0);
    assert(av_dict_set(&f->metadata, "original", ref ? "ref" : "main", 0) == 0);
    for (int c = 0; c < desc->nb_components; c++) {
        int sx = c == 1 || c == 2 ? desc->log2_chroma_w : 0;
        int sy = c == 1 || c == 2 ? desc->log2_chroma_h : 0;
        int w = (width + (1 << sx) - 1) >> sx;
        int h = (height + (1 << sy) - 1) >> sy;
        if ((n + c + ref) & 1) {
            f->data[c] += (h-1) * f->linesize[c];
            f->linesize[c] = -f->linesize[c];
        }
        for (int y = 0; y < h; y++) {
            uint8_t *row = f->data[c] + y * f->linesize[c];
            memset(row, 0, abs(f->linesize[c]));
            for (int x = 0; x < w; x++) {
                unsigned v = (x*491 + y*179 + (x*y ^ (c+1)*139) + n*59) & mask;
                if (ref && n != 2 && ((x + 3*y) & 3)) v ^= mask >> (n % 3);
                if (mask == 255) row[x] = v;
                else ((uint16_t *)row)[x] = v;
            }
        }
    }
    return f;
}

static AVFilterContext *source(AVFilterGraph *g, const char *name, enum AVPixelFormat fmt,
                               int width, int height, int den)
{
    AVFilterContext *src = NULL;
    char args[192];
    snprintf(args, sizeof(args), "video_size=%dx%d:pix_fmt=%s:time_base=1/%d:pixel_aspect=1/1:frame_rate=7/1",
             width, height, av_get_pix_fmt_name(fmt), den);
    assert(avfilter_graph_create_filter(&src, avfilter_get_by_name("buffer"), name, args, NULL, g) >= 0);
    return src;
}

static void graph_case(enum AVPixelFormat fmt, int mismatch)
{
    const int w = 53, h = 39;
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *main, *ref, *filter, *sink;
    AVFrame *holds[4] = {NULL}, *out = av_frame_alloc();
    assert(g && out);
    g->nb_threads = 1;
    main = source(g, "main", fmt, w, h, 7);
    ref = source(g, "reference", fmt, w + mismatch, h, 14);
    assert(avfilter_graph_create_filter(&filter, avfilter_get_by_name("ssim"), "measure",
            "stats_file=-:eof_action=pass:enable=not(eq(n,1))", NULL, g) >= 0);
    assert(avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, g) >= 0);
    assert(avfilter_link(main, 0, filter, 0) >= 0 && avfilter_link(ref, 0, filter, 1) >= 0);
    assert(avfilter_link(filter, 0, sink, 0) >= 0);
    int ret = avfilter_graph_config(g, NULL);
    printf("config %s %d\n", av_get_pix_fmt_name(fmt), ret);
    if (mismatch) {
        assert(ret == AVERROR(EINVAL));
        goto done;
    }
    assert(ret >= 0 && av_buffersink_get_frame(sink, out) == AVERROR(EAGAIN));
    for (int n = 0; n < 3; n++) {
        AVFrame *second = picture(fmt, w, h, n, 1);
        assert(av_buffersrc_add_frame(ref, second) >= 0);
        av_frame_free(&second);
    }
    assert(av_buffersrc_close(ref, 6, 0) >= 0);
    for (int n = 0; n < 4; n++) {
        holds[n] = picture(fmt, w, h, n, 0);
        assert(av_buffersrc_write_frame(main, holds[n]) >= 0);
    }
    assert(av_buffersrc_close(main, 4, 0) >= 0);
    for (int n = 0; n < 4; n++) {
        assert(av_buffersink_get_frame(sink, out) >= 0);
        const AVDictionaryEntry *orig = av_dict_get(out->metadata, "original", NULL, 0);
        const AVDictionaryEntry *all = av_dict_get(out->metadata, "lavfi.ssim.All", NULL, 0);
        const AVDictionaryEntry *it = NULL;
        assert(orig && !strcmp(orig->value, "main"));
        assert(out->data[0] == holds[n]->data[0] && out->linesize[0] == holds[n]->linesize[0]);
        assert(out->pts == av_rescale_q(n, (AVRational){1, 7}, av_buffersink_get_time_base(sink)));
        assert(!!all == (n == 0 || n == 2));
        printf("frame %d %" PRId64 " %" PRId64 " %d", n, out->pts, out->duration, out->linesize[0]);
        while ((it = av_dict_iterate(out->metadata, it)))
            printf(" %s=%s", it->key, it->value);
        putchar('\n');
        av_frame_unref(out);
    }
    assert(av_buffersink_get_frame(sink, out) == AVERROR_EOF);
    assert(av_buffersink_get_frame(sink, out) == AVERROR_EOF);
done:
    for (int n = 0; n < 4; n++) av_frame_free(&holds[n]);
    av_frame_free(&out);
    avfilter_graph_free(&g);
}

int main(void)
{
    const int original_cpu = av_get_cpu_flags();
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    av_log_set_callback(observe_log);
    for (unsigned i = 0; i < sizeof modes / sizeof *modes; i++) {
        assert(!fesetround(modes[i]));
        for (int dispatch = 0; dispatch < 2; dispatch++) {
            av_force_cpu_flags(dispatch ? original_cpu : 0);
            graph_case(AV_PIX_FMT_GBRP, 0);
            graph_case(AV_PIX_FMT_YUV420P10, 0);
        }
    }
    graph_case(AV_PIX_FMT_GRAY8, 1);
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *filter = NULL;
    assert(graph);
    int result = avfilter_graph_create_filter(&filter, avfilter_get_by_name("ssim"), "refusal",
                                               "stats_file=/dev/null/ssim.log", NULL, graph);
    printf("stats open %d\n", result);
    assert(result == AVERROR(ENOTDIR));
    avfilter_graph_free(&graph);
    assert(!fesetround(FE_TONEAREST));
    return 0;
}
