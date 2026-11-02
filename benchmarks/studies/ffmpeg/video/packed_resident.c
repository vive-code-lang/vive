// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// One public libavfilter graph. The four raw frames are resident before the graph clock.
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *source, *sinks[4];
    AVFrame *input[4], *output;
    unsigned outputs;
} Replay;

static void require(int status) {
    if (status < 0) {
        char text[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(status, text, sizeof(text));
        fprintf(stderr, "registered filter failed: %s\n", text);
        exit(2);
    }
}

static uint64_t ns(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) exit(2);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static void prepare(Replay *r, int width, int height, const char *format_name,
                    const char *filter_name, const char *planes, const char *input_file) {
    enum AVPixelFormat format = av_get_pix_fmt(format_name);
    const int bytes = av_image_get_buffer_size(format, width, height, 1);
    require(bytes);
    uint8_t *raw = malloc((size_t)bytes);
    FILE *in = fopen(input_file, "rb");
    if (!raw || !in) exit(2);
    uint8_t *planes_in[4];
    int pitch[4];
    require(av_image_fill_arrays(planes_in, pitch, raw, format, width, height, 1));
    for (int i = 0; i < 4; ++i) {
        AVFrame *f = r->input[i] = av_frame_alloc();
        if (!f || fread(raw, 1, (size_t)bytes, in) != (size_t)bytes) exit(2);
        f->format = format;
        f->width = width;
        f->height = height;
        require(av_frame_get_buffer(f, 32));
        av_image_copy(f->data, f->linesize, (const uint8_t *const *)planes_in, pitch, format, width, height);
    }
    fclose(in);
    free(raw);
    r->graph = avfilter_graph_alloc();
    r->output = av_frame_alloc();
    if (!r->graph || !r->output) exit(2);
    r->graph->nb_threads = 1;
    char options[128];
    snprintf(options, sizeof(options), "video_size=%dx%d:pix_fmt=%d:time_base=1/25:pixel_aspect=1/1", width, height, format);
    require(avfilter_graph_create_filter(&r->source, avfilter_get_by_name("buffer"), "input", options, NULL, r->graph));
    AVFilterContext *filter;
    require(avfilter_graph_create_filter(&filter, avfilter_get_by_name(filter_name), "planes",
                                         !strcmp(planes, "-") ? NULL : planes, NULL, r->graph));
    require(avfilter_link(r->source, 0, filter, 0));
    r->outputs = filter->nb_outputs;
    if (!r->outputs || r->outputs > 4) exit(2);
    for (unsigned n = 0; n < r->outputs; ++n) {
        char name[16];
        snprintf(name, sizeof(name), "out%u", n);
        require(avfilter_graph_create_filter(&r->sinks[n], avfilter_get_by_name("buffersink"), name, NULL, NULL, r->graph));
        require(avfilter_link(filter, n, r->sinks[n], 0));
    }
    require(avfilter_graph_config(r->graph, NULL));
}

static uint64_t pass(Replay *r, unsigned frame_no, uint64_t sum, FILE **files) {
    AVFrame *source = r->input[frame_no % 4];
    source->pts = frame_no;
    require(av_buffersrc_add_frame_flags(r->source, source, AV_BUFFERSRC_FLAG_KEEP_REF));
    for (unsigned n = 0; n < r->outputs; ++n) {
        AVFrame *f = r->output;
        require(av_buffersink_get_frame(r->sinks[n], f));
        const int width = av_image_get_linesize(f->format, f->width, 0);
        require(width);
        if (files[n]) {
            for (int y = 0; y < f->height; ++y)
                if (fwrite(f->data[0] + y*(ptrdiff_t)f->linesize[0], 1, width, files[n]) != (size_t)width) exit(2);
        }
        sum = sum * 65599 + f->data[0][0] + 256u * f->data[0][(f->height-1)*(ptrdiff_t)f->linesize[0]+width-1];
        av_frame_unref(f);
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc != 9) return 2;
    Replay r = {0};
    unsigned frames = (unsigned)strtoul(argv[7], NULL, 10);
    prepare(&r, atoi(argv[1]), atoi(argv[2]), argv[3], argv[4], argv[5], argv[6]);
    FILE *files[4] = {0};
    if (strcmp(argv[8], "-")) {
        for (unsigned n = 0; n < r.outputs; ++n) {
            char name[4096];
            snprintf(name, sizeof(name), "%s/plane%u.raw", argv[8], n);
            files[n] = fopen(name, "wb");
            if (!files[n]) return 2;
        }
    }
    uint64_t warm = 0;
    for (unsigned i = 0; i < 4; ++i) warm = pass(&r, i, warm, files);
    for (unsigned n = 0; n < r.outputs; ++n) {
        if (files[n]) fclose(files[n]);
        files[n] = NULL;
    }
    uint64_t sum = 0, wall = ns(CLOCK_MONOTONIC), cpu = ns(CLOCK_PROCESS_CPUTIME_ID);
    for (unsigned i = 0; i < frames; ++i) sum = pass(&r, i+4, sum, files);
    cpu = ns(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    wall = ns(CLOCK_MONOTONIC) - wall;
    printf("%u %u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", frames, r.outputs, warm, sum, wall, cpu);
    for (unsigned i = 0; i < 4; ++i) av_frame_free(&r.input[i]);
    av_frame_free(&r.output);
    avfilter_graph_free(&r.graph);
    return 0;
}
