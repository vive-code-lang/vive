/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* A registered buffer -> transpose -> buffersink graph. The sink's test
 * allocator supplies observable guards and either sign of output linesize. */
#include "config.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GUARD = 64, PAD = 0xad };
static int output_sign, allocations;
static avfilter_execute_func *native_execute;
static int slice_jobs;

/* Count the actual slice request, then forward it to the original FFmpeg
 * executor unchanged (including its thread pool and per-job return array). */
static int observe_slices(AVFilterContext *ctx, avfilter_action_func *action,
                          void *arg, int *ret, int jobs)
{
    slice_jobs += jobs;
    return native_execute(ctx, action, arg, ret, jobs);
}

static void require(int condition, const char *why)
{
    if (!condition) { fprintf(stderr, "%s\n", why); exit(1); }
}

static void check(int rc)
{
    if (rc < 0) {
        char error[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(rc, error, sizeof(error));
        fprintf(stderr, "%s\n", error);
        exit(1);
    }
}

static int geometry(const AVFrame *f, int bytes[4], int rows[4])
{
    ptrdiff_t pitches[4];
    size_t sizes[4];
    check(av_image_fill_linesizes(bytes, f->format, f->width));
    for (int p = 0; p < 4; ++p) pitches[p] = bytes[p];
    check(av_image_fill_plane_sizes(sizes, f->format, f->height, pitches));
    int planes = av_pix_fmt_count_planes(f->format);
    for (int p = 0; p < planes; ++p) rows[p] = sizes[p] / bytes[p];
    return planes;
}

static AVFrame *make_frame(int fmt, int width, int height, int sign)
{
    AVFrame *f = av_frame_alloc();
    require(f != NULL, "allocating frame");
    f->format = fmt; f->width = width; f->height = height;
    int bytes[4], rows[4], planes = geometry(f, bytes, rows);
    for (int p = 0; p < planes; ++p) {
        int reverse = (sign & 1) ^ ((sign & 2) && (p & 1));
        int pitch = (bytes[p] + 63) / 32 * 32;
        f->buf[p] = av_buffer_alloc(2*GUARD + (size_t)pitch*rows[p]);
        require(f->buf[p] != NULL, "allocating plane");
        memset(f->buf[p]->data, PAD, f->buf[p]->size);
        f->linesize[p] = reverse ? -pitch : pitch;
        f->data[p] = f->buf[p]->data + GUARD + (reverse ? (rows[p]-1)*pitch : 0);
    }
    return f;
}

static AVFrame *sink_buffer(AVFilterLink *link, int w, int h)
{
    ++allocations;
    return make_frame(link->format, w, h, output_sign);
}

static void guard(const uint8_t *ptr, size_t n)
{
    for (size_t i = 0; i < n; ++i) require(ptr[i] == PAD, "plane padding was modified");
}

int main(int argc, char **argv)
{
    if (argc != 10) return 2;
    int fmt = av_get_pix_fmt(argv[1]), w = atoi(argv[2]), h = atoi(argv[3]);
    int threads = atoi(argv[6]), sign = atoi(argv[7]);
    AVRational sar = {atoi(argv[8]), atoi(argv[9])};
    output_sign = (sign >> 1 & 1) | (sign >> 2 & 2);
    AVFilterGraph *g = avfilter_graph_alloc();
    require(g != NULL, "allocating graph");
    g->nb_threads = threads;
    avfilter_graph_set_auto_convert(g, AVFILTER_AUTO_CONVERT_NONE);
    AVFilterContext *src, *transpose, *sink;
    char opts[256];
    snprintf(opts, sizeof(opts), "video_size=%dx%d:pix_fmt=%d:time_base=1/90000:pixel_aspect=%d/%d:range=pc",
             w, h, fmt, sar.num, sar.den);
    check(avfilter_graph_create_filter(&src, avfilter_get_by_name("buffer"), "src", opts, NULL, g));
    snprintf(opts, sizeof(opts), "dir=%s:passthrough=%s", argv[4], argv[5]);
    check(avfilter_graph_create_filter(&transpose, avfilter_get_by_name("transpose"), "rotate", opts, NULL, g));
    check(avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, g));
    check(avfilter_link(src, 0, transpose, 0));
    check(avfilter_link(transpose, 0, sink, 0));
    check(avfilter_graph_config(g, NULL));
    sink->input_pads[0].get_buffer.video = sink_buffer;
    native_execute = fffilterctx(transpose)->execute;
    fffilterctx(transpose)->execute = observe_slices;

    AVFrame *in = make_frame(fmt, w, h, (sign & 1) | (sign >> 1 & 2));
    int bytes[4], rows[4], planes = geometry(in, bytes, rows);
    uint8_t *saved[4];
    for (int p = 0; p < planes; ++p) {
        for (int y = 0; y < rows[p]; ++y)
            require(fread(in->data[p] + (ptrdiff_t)y*in->linesize[p], 1, bytes[p], stdin) == (size_t)bytes[p],
                    "incomplete input row");
        saved[p] = av_memdup(in->buf[p]->data, in->buf[p]->size);
        require(saved[p] != NULL, "saving input plane");
    }
    require(fgetc(stdin) == EOF, "input has unused bytes");
    in->pts = 42; in->duration = 3; in->sample_aspect_ratio = sar;
    in->color_range = AVCOL_RANGE_JPEG;
    check(av_dict_set(&in->metadata, "transpose-fixture", "preserved", 0));
    check(av_buffersrc_add_frame_flags(src, in, AV_BUFFERSRC_FLAG_KEEP_REF));
    AVFrame *out = av_frame_alloc();
    check(av_buffersink_get_frame(sink, out));
    int shared = in->buf[0]->data == out->buf[0]->data;
    const AVDictionaryEntry *tag = av_dict_get(out->metadata, "transpose-fixture", NULL, 0);
    require(out->pts == 42 && out->duration == 3 && out->color_range == AVCOL_RANGE_JPEG &&
            tag && !strcmp(tag->value, "preserved"), "frame metadata changed");
    require(out->format == fmt && geometry(out, bytes, rows) == planes, "output pixel format changed");
    int negative_mask = 0;
    for (int p = 0; p < planes; ++p) {
        require(!memcmp(saved[p], in->buf[p]->data, in->buf[p]->size), "input plane changed");
        av_free(saved[p]);
        int pitch = abs(out->linesize[p]);
        negative_mask |= (out->linesize[p] < 0) << p;
        const uint8_t *base = out->buf[p]->data;
        guard(base, GUARD);
        for (int y = 0; y < rows[p]; ++y) {
            guard(base + GUARD + (size_t)y*pitch + bytes[p], pitch - bytes[p]);
            require(fwrite(out->data[p] + (ptrdiff_t)y*out->linesize[p], 1, bytes[p], stdout) ==
                    (size_t)bytes[p], "writing output row");
        }
        guard(base + GUARD + (size_t)rows[p]*pitch, GUARD);
    }
    AVFilterLink *link = sink->inputs[0];
    fprintf(stderr, "TRANSPOSE %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
            out->width, out->height, out->sample_aspect_ratio.num, out->sample_aspect_ratio.den,
            link->w, link->h, link->sample_aspect_ratio.num, link->sample_aspect_ratio.den,
            shared, allocations, negative_mask, ff_filter_get_nb_threads(transpose), slice_jobs);
    av_frame_unref(out);
    check(av_buffersrc_close(src, 45, 0));
    require(av_buffersink_get_frame(sink, out) == AVERROR_EOF, "expected one output frame then EOF");
    av_frame_free(&in); av_frame_free(&out); avfilter_graph_free(&g);
    return 0;
}
