/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/filters.h"
#include "libavfilter/video.h"

/* This downstream pad chooses the actual buffer supplied to FFmpeg's source. */
static int direction, allocations;
static const int guard = 31;

static AVFrame *get_buffer(AVFilterLink *link, int w, int h)
{
    AVFrame *f = av_frame_alloc();
    av_assert0(f && w == 4096 && h == 4096);
    int planes = av_pix_fmt_count_planes(link->format);
    const int active = planes == 1 ? w * 3 : w;
    const int padding[] = { 16, 64, 128 };
    int shared = abs(direction) == 2;
    int size = (active + 128) * (h - 1) + active + 2 * guard;
    f->width = w;
    f->height = h;
    f->format = link->format;
    for (int p = 0; p < planes; p++) {
        f->buf[p] = shared && p ? av_buffer_ref(f->buf[0]) : av_buffer_alloc(size);
        av_assert0(f->buf[p]);
        memset(f->buf[p]->data, 0xa5, size);
        f->linesize[p] = (direction < 0 ? -1 : 1) * (active + padding[shared ? 0 : p]);
        f->data[p] = f->buf[p]->data + guard;
        if (direction < 0)
            f->data[p] += (active + 128) * (h - 1);
    }
    allocations++;
    return f;
}

static const AVFilterPad capture_inputs[] = {
    { .name = "default", .type = AVMEDIA_TYPE_VIDEO, .get_buffer.video = get_buffer },
};

static const FFFilter capture = {
    .p.name = "testsrc_registration_capture",
    .p.flags = AVFILTER_FLAG_METADATA_ONLY,
    FILTER_INPUTS(capture_inputs),
    FILTER_OUTPUTS(ff_video_default_filterpad),
};

/* Check the entire backing store, including padding and both canaries. */
static size_t check_frame(const AVFrame *frame)
{
    size_t inspected = 0;
    const int rgb = frame->format == AV_PIX_FMT_RGB24;
    for (int plane = 0; plane < (rgb ? 1 : 3); plane++) {
        const AVBufferRef *buffer = frame->buf[plane];
        int aliased = !rgb && frame->buf[0]->data == frame->buf[2]->data;
        uint8_t *expected = malloc(buffer->size);
        av_assert0(expected);
        memset(expected, 0xa5, buffer->size);
        uint8_t *origin = expected + (frame->data[plane] - buffer->data);
        int stride = frame->linesize[!rgb && plane ? 3 - plane : plane];
        for (int y = 0; y < 4096; y++) {
            uint8_t *row = origin + (ptrdiff_t)y * stride;
            for (int x = 0; x < 4096; x++) {
                if (rgb) {
                    row[3 * x + 0] = x & 255;
                    row[3 * x + 1] = y & 255;
                    row[3 * x + 2] = (x / 256) + 16 * (y / 256);
                } else if (aliased) {
                    /* The original writes V after Y and U into this same row. */
                    row[x] = y / 16;
                } else {
                    int high = x >= 2048;
                    int folded = high ? 4095 - x : x;
                    row[x] = plane == 0 ? folded / 8 : plane == 1 ?
                             (y & 15) + 16 * (folded & 7) + 128 * high : y / 16;
                }
            }
        }
        av_assert0(!memcmp(buffer->data, expected, buffer->size));
        inspected += buffer->size;
        free(expected);
    }
    return inspected;
}

int main(int argc, char **argv)
{
    av_assert0(argc == 8);
    const char *name = argv[1], *fmt = argv[2], *rate = argv[3], *duration = argv[4];
    direction = atoi(argv[5]);
    int count = atoi(argv[6]), threads = atoi(argv[7]);
    char options[200], format[100];
    snprintf(options, sizeof(options), "rate=%s:duration=%s:sar=3/2", rate, duration);
    snprintf(format, sizeof(format), "pix_fmts=%s", fmt);
    AVFilterGraph *graph = avfilter_graph_alloc();
    av_assert0(graph);
    graph->nb_threads = threads;
    AVFilterContext *src, *pad, *formats, *sink;
    av_assert0(!avfilter_graph_create_filter(&src,avfilter_get_by_name(name),name,options,NULL,graph));
    av_assert0(!avfilter_graph_create_filter(&pad,&capture.p,"capture",NULL,NULL,graph));
    av_assert0(!avfilter_graph_create_filter(&formats,avfilter_get_by_name("format"),"format",format,NULL,graph));
    av_assert0(!avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,graph));
    av_assert0(!avfilter_link(src,0,pad,0) && !avfilter_link(pad,0,formats,0) && !avfilter_link(formats,0,sink,0));
    av_assert0(!avfilter_graph_config(graph,NULL));
    int no_demand = fffilter(src->filter)->activate(src);
    av_assert0(no_demand == FFERROR_NOT_READY && !allocations);
    AVFrame *frame = av_frame_alloc(), *retained = NULL;
    size_t inspected = 0;
    for (int i = 0; i < count; i++) {
        av_assert0(!av_buffersink_get_frame(sink,frame));
        av_assert0(frame->format == av_get_pix_fmt(fmt) && frame->width == 4096 && frame->height == 4096);
        av_assert0(frame->pts == i && frame->duration == 1 && frame->pict_type == AV_PICTURE_TYPE_I);
        av_assert0((frame->flags & AV_FRAME_FLAG_KEY) && !(frame->flags & AV_FRAME_FLAG_INTERLACED));
        av_assert0(frame->sample_aspect_ratio.num == 3 && frame->sample_aspect_ratio.den == 2);
        if (!i) {
            retained = av_frame_clone(frame);
            av_assert0(retained);
            inspected = check_frame(retained);
            av_assert0(!av_frame_make_writable(frame) && frame->data[0] != retained->data[0]);
            frame->data[0][0] ^= 255;
        } else {
            av_assert0(frame->buf[0] != retained->buf[0] && frame->data[0] == retained->data[0]);
            av_assert0(frame->data[0][0] == 0);
        }
        av_frame_unref(frame);
    }
    int eof = av_buffersink_get_frame(sink,frame);
    av_assert0(eof == AVERROR_EOF && allocations == !!count);
    printf("{\"name\":\"%s\",\"format\":\"%s\",\"rate\":\"%s\",\"duration\":\"%s\",\"direction\":%d,\"frames\":%d,\"allocations\":%d,\"no_demand\":%d,\"eof\":%d,\"inspected_backing_bytes\":%zu,\"threads\":%d}\n",name,fmt,rate,duration,direction,count,allocations,no_demand,eof,inspected,threads);
    av_frame_free(&frame);
    avfilter_graph_free(&graph);
    if (retained) av_assert0(retained->data[0][0] == 0);
    av_frame_free(&retained);
}
