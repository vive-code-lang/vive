/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <fenv.h>
#include <sched.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"

static void task_masks(void)
{
    DIR *d = opendir("/proc/self/task");
    struct dirent *e;
    int comma = 0;
    while (d && (e = readdir(d))) {
        int tid = atoi(e->d_name);
        cpu_set_t mask;
        if (tid <= 0 || sched_getaffinity(tid, sizeof(mask), &mask)) continue;
        printf("%s[%d,[", comma++ ? "," : "", tid);
        int next = 0;
        for (int i = 0; i < CPU_SETSIZE; i++) if (CPU_ISSET(i, &mask)) printf("%s%d", next++ ? "," : "", i);
        printf("]]");
    }
    if (d) closedir(d);
}

static int64_t nanos(clockid_t id)
{
    struct timespec t;
    clock_gettime(id, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static AVFilterContext *append(AVFilterGraph *g, AVFilterContext *parent,
                               const char *type, const char *name, const char *args)
{
    AVFilterContext *filter = NULL;
    av_assert0(avfilter_graph_create_filter(&filter, avfilter_get_by_name(type), name, args, NULL, g) >= 0);
    if (parent) av_assert0(avfilter_link(parent, 0, filter, 0) == 0);
    return filter;
}

static int rows(const AVPixFmtDescriptor *desc, int plane, int height)
{
    return plane == 1 || plane == 2 ? AV_CEIL_RSHIFT(height, desc->log2_chroma_h) : height;
}

int main(int argc, char **argv)
{
    if (argc != 15 && argc != 16) {
        fprintf(stderr, "resident mode width height format scale delta planes layout frames dispatch pattern threads out command [rounding]\n");
        return 2;
    }
    if (argc == 16) {
        int mode = !strcmp(argv[15], "down") ? FE_DOWNWARD : !strcmp(argv[15], "up") ? FE_UPWARD :
                   !strcmp(argv[15], "zero") ? FE_TOWARDZERO : FE_TONEAREST;
        av_assert0(fesetround(mode) == 0);
    }
    int timed = !strcmp(argv[1], "bench"), width = atoi(argv[2]), height = atoi(argv[3]);
    enum AVPixelFormat fmt = av_get_pix_fmt(argv[4]);
    int layout = atoi(argv[8]), count = atoi(argv[9]), pattern = atoi(argv[11]);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    av_assert0(desc && width > 0 && height > 0 && count > 0);
    if (!strcmp(argv[10], "scalar")) av_force_cpu_flags(0);
    else if (!strcmp(argv[10], "no-icl")) av_force_cpu_flags(av_get_cpu_flags() & ~AV_CPU_FLAG_AVX512ICL);
    else av_assert0(!strcmp(argv[10], "auto"));
    int planes = av_pix_fmt_count_planes(fmt), active[4];
    av_assert0(av_image_fill_linesizes(active, fmt, width) == 0);
    AVFilterGraph *graph = avfilter_graph_alloc();
    av_assert0(graph);
    graph->nb_threads = atoi(argv[12]);
    char opts[256];
    snprintf(opts, sizeof(opts), "video_size=%dx%d:pix_fmt=%d:time_base=1/25:pixel_aspect=1/1", width, height, fmt);
    AVFilterContext *src = append(graph, NULL, "buffer", "source", opts);
    snprintf(opts, sizeof(opts), "planes=%s:scale=%s:delta=%s", argv[7], argv[5], argv[6]);
    AVFilterContext *sobel = append(graph, src, "sobel", "sobel", opts);
    AVFilterContext *last = layout & 4 ? append(graph, sobel, "vflip", "output-flip", NULL) : sobel;
    AVFilterContext *sink = append(graph, last, "buffersink", "sink", NULL);
    av_assert0(avfilter_graph_config(graph, NULL) == 0);
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    av_assert0(in && out);
    in->format = fmt; in->width = width; in->height = height; in->duration = 1;
    av_assert0(av_frame_get_buffer(in, layout & 2 ? 128 : 32) == 0);
    int depth = desc->comp[0].depth, step = (depth + 7) / 8, mask = (1 << depth) - 1;
    for (int p = 0; p < planes; p++) {
        int h = rows(desc, p, height), w = active[p] / step;
        for (int y = 0; y < h; y++) {
            uint8_t *buf = in->data[p] + (ptrdiff_t)y * in->linesize[p];
            memset(buf, 0xc3, in->linesize[p]);
            for (int x = 0; x < w; x++) {
                unsigned v = pattern == 1 ? (unsigned)(x == w/2 && y == h/2) :
                             pattern == 2 ? (((x ^ y) & 1) ? mask : 0) :
                             (unsigned)((x * 109 + y * 149 + p * 257 + x * y * 7) & mask);
                if (step == 1) buf[x] = v;
                else { uint16_t half = v; memcpy(buf + 2*x, &half, 2); }
            }
        }
        if (layout & 1) { in->data[p] += (ptrdiff_t)(h - 1) * in->linesize[p]; in->linesize[p] *= -1; }
    }
    FILE *file = !timed ? fopen(argv[13], "wb") : NULL;
    if (!timed) av_assert0(file);
    int warmup = timed ? 3 : 0;
    int64_t wall = 0, cpu = 0;
    unsigned first = 0;
    int input_stride = in->linesize[0], sink_stride = 0;
    for (int i = -warmup; i < count; i++) {
        if (timed && i == 0) { wall = nanos(CLOCK_MONOTONIC); cpu = nanos(CLOCK_PROCESS_CPUTIME_ID); }
        if (i == 1 && strcmp(argv[14], "-"))
            av_assert0(avfilter_graph_send_command(graph, "sobel", "planes", argv[14], NULL, 0, 0) == 0);
        in->pts = i + warmup;
        av_assert0(av_buffersrc_add_frame_flags(src, in, AV_BUFFERSRC_FLAG_KEEP_REF) == 0);
        av_assert0(av_buffersink_get_frame(sink, out) == 0);
        av_assert0(out->pts == in->pts && out->duration == 1 && out->format == fmt);
        first += out->data[0][0];
        sink_stride = out->linesize[0];
        if (file) for (int p = 0; p < planes; p++) {
            for (int y = 0; y < rows(desc, p, height); y++)
                av_assert0(fwrite(out->data[p] + (ptrdiff_t)y * out->linesize[p], 1, active[p], file) == (size_t)active[p]);
        }
        av_frame_unref(out);
    }
    if (timed) { cpu = nanos(CLOCK_PROCESS_CPUTIME_ID) - cpu; wall = nanos(CLOCK_MONOTONIC) - wall; }
    if (file) av_assert0(fclose(file) == 0);
    av_assert0(av_buffersrc_close(src, count + warmup, 0) == 0 && av_buffersink_get_frame(sink, out) == AVERROR_EOF);
    printf("{\"frames\":%d,\"first\":%u,\"input_stride\":%d,\"sink_stride\":%d,\"cpu_ns\":%"PRId64",\"wall_ns\":%"PRId64",\"tasks\":[", count, first, input_stride, sink_stride, cpu, wall);
    if (!timed && graph->nb_threads > 1) task_masks();
    printf("]}\n");
    av_frame_free(&in); av_frame_free(&out); avfilter_graph_free(&graph);

    return 0;
}
