/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/avutil.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

struct Run {
    AVFilterGraph *graph;
    AVFilterContext *src, *sink;
    AVFrame *input[2], *out;
    unsigned w[4], h[4], unit[4];
    int planes, clockwise;
};

static void check(int err) {
    if (err < 0) { fprintf(stderr, "%s\n", av_err2str(err)); exit(1); }
}

static void setup(struct Run *r, enum AVPixelFormat fmt, int w, int h, const char *dir) {
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    int steps[4];
    av_image_fill_max_pixsteps(steps, NULL, desc);
    r->planes = av_pix_fmt_count_planes(fmt);
    r->clockwise = !strcmp(dir, "clock");
    for (int p = 0; p < r->planes; ++p) {
        r->unit[p] = steps[p];
        r->w[p] = p == 1 || p == 2 ? AV_CEIL_RSHIFT(w, desc->log2_chroma_w) : w;
        r->h[p] = p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, desc->log2_chroma_h) : h;
    }
    r->graph = avfilter_graph_alloc();
    r->out = av_frame_alloc();
    if (!r->graph || !r->out) exit(1);
    r->graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(r->graph, AVFILTER_AUTO_CONVERT_NONE);
    AVFilterContext *transpose;
    char opts[128];
    snprintf(opts, sizeof opts, "video_size=%dx%d:pix_fmt=%d:time_base=1/30:pixel_aspect=5/3", w, h, fmt);
    check(avfilter_graph_create_filter(&r->src, avfilter_get_by_name("buffer"), "s", opts, NULL, r->graph));
    snprintf(opts, sizeof opts, "dir=%s:passthrough=none", dir);
    check(avfilter_graph_create_filter(&transpose, avfilter_get_by_name("transpose"), "t", opts, NULL, r->graph));
    check(avfilter_graph_create_filter(&r->sink, avfilter_get_by_name("buffersink"), "d", NULL, NULL, r->graph));
    check(avfilter_link(r->src, 0, transpose, 0));
    check(avfilter_link(transpose, 0, r->sink, 0));
    check(avfilter_graph_config(r->graph, NULL));
    for (int i = 0; i < 2; ++i) {
        AVFrame *f = r->input[i] = av_frame_alloc();
        if (!f) exit(1);
        f->format = fmt; f->width = w; f->height = h;
        f->sample_aspect_ratio = (AVRational){5, 3}; f->duration = 1;
        check(av_frame_get_buffer(f, 64));
        for (int p = 0; p < r->planes; ++p) {
            for (unsigned y = 0; y < r->h[p]; ++y) {
                uint8_t *row = f->data[p] + y * f->linesize[p];
                for (unsigned x = 0; x < r->w[p] * r->unit[p]; ++x)
                    row[x] = x * 43 + y * 71 + (x * y >> 1) + p * 31 + i * 107;
            }
        }
    }
}

/* Test the full visible output against source coordinates, including chroma tails. */
static void verify(struct Run *r, const AVFrame *in, int emit) {
    AVFrame *out = r->out;
    if (out->width != in->height || out->height != in->width || out->format != in->format ||
        out->pts != in->pts || out->duration != in->duration ||
        out->sample_aspect_ratio.num != 3 || out->sample_aspect_ratio.den != 5) {
        fputs("incorrect output geometry, format, timestamp, duration or aspect\n", stderr); exit(1);
    }
    for (int p = 0; p < r->planes; ++p) {
        for (unsigned y = 0; y < r->w[p]; ++y) {
            const uint8_t *row = out->data[p] + y * out->linesize[p];
            for (unsigned x = 0; x < r->h[p]; ++x) {
                unsigned sx = r->clockwise ? y : r->w[p] - 1 - y;
                unsigned sy = r->clockwise ? r->h[p] - 1 - x : x;
                const uint8_t *pixel = in->data[p] + sy * in->linesize[p] + sx * r->unit[p];
                if (memcmp(row + x * r->unit[p], pixel, r->unit[p])) {
                    fprintf(stderr, "plane %d pixel (%u,%u) differs\n", p, x, y); exit(1);
                }
            }
            size_t n = r->h[p] * r->unit[p];
            if (emit && fwrite(row, 1, n, stdout) != n) exit(1);
        }
    }
}

static void frame(struct Run *r, int64_t pts, int check_pixels, int emit) {
    AVFrame *in = r->input[pts & 1];
    in->pts = pts;
    check(av_buffersrc_add_frame_flags(r->src, in, AV_BUFFERSRC_FLAG_KEEP_REF));
    check(av_buffersink_get_frame(r->sink, r->out));
    if (check_pixels) verify(r, in, emit);
    av_frame_unref(r->out);
}

static uint64_t nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(1);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    int w = atoi(argv[2]), h = atoi(argv[3]), count = atoi(argv[5]);
    enum AVPixelFormat fmt = av_get_pix_fmt(argv[1]);
    if (fmt == AV_PIX_FMT_NONE || w < 1 || h < 1 || count < 0 ||
        (strcmp(argv[4], "clock") && strcmp(argv[4], "cclock"))) return 2;
    struct Run r = {0};
    setup(&r, fmt, w, h, argv[4]);
    frame(&r, 0, 1, !count); frame(&r, 1, 1, !count);
    if (count) {
        uint64_t start = nanos();
        for (int i = 0; i < count; ++i) frame(&r, (int64_t)i + 2, 0, 0);
        uint64_t elapsed = nanos() - start;
        frame(&r, (int64_t)count + 2, 1, 0); frame(&r, (int64_t)count + 3, 1, 0);
        printf("%" PRIu64 "\n", elapsed);
    }
    av_frame_free(&r.input[0]); av_frame_free(&r.input[1]); av_frame_free(&r.out);
    avfilter_graph_free(&r.graph);
    return 0;
}
