/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/psnr.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int rows(int generic)
{
    const int widths[] = { 0, 1, 7, 31, 32, 33, 63, 64, 65, 257, 70001 };
    const int depths[] = { 8, 9, 10, 12, 14, 15, 16 };
    uint8_t *a = av_malloc(2 * 70002), *b = av_malloc(2 * 70002);
    if (!a || !b) return 1;
    for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); d++) {
        PSNRDSPContext dsp;
        int depth = depths[d], mask = (1 << depth) - 1;
        ff_psnr_init(&dsp, depth);
        for (int pattern = 0; pattern < 2 + (depth == 15); pattern++) {
            for (int i = 0; i < 70001; i++) {
                int x = pattern ? 0 : i * 6271 & mask;
                int y = pattern == 2 ? 65535 : pattern ? mask : (i * 1487 + 501) & mask;
                if (depth == 8) { a[i] = x; b[i] = y; }
                else { ((uint16_t *)a)[i] = x; ((uint16_t *)b)[i] = y; }
            }
            for (unsigned j = 0; j < sizeof(widths) / sizeof(*widths); j++) {
                uint64_t got = dsp.sse_line(a, b, widths[j]), sum = 0;
                for (int i = 0; i < widths[j]; i++) {
                    int64_t delta = depth == 8 ? a[i] - b[i] : ((uint16_t *)a)[i] - ((uint16_t *)b)[i];
                    sum += delta * delta;
                }
                if (depth == 8) sum = (uint32_t)sum;
                printf("row %d %d %d %d %"PRIu64"\n", generic, depth, pattern, widths[j], got);
                if ((generic || depth != 15) && got != sum) return 1;
            }
        }
    }
    av_free(a); av_free(b);
    return 0;
}

static AVFrame *make_frame(int reference, int sequence, int flipped)
{
    AVFrame *f = av_frame_alloc();
    if (!f) return NULL;
    f->format = AV_PIX_FMT_YUV420P10;
    f->width = 17;
    f->height = 9;
    f->time_base = (AVRational){ 1, reference ? 50 : 25 };
    f->pts = sequence * (reference ? 2 : 1);
    f->duration = reference ? 2 : 1;
    f->color_range = reference ? AVCOL_RANGE_MPEG : AVCOL_RANGE_JPEG;
    if (av_frame_get_buffer(f, 32) < 0 || av_dict_set_int(&f->metadata, "native.input", sequence, 0) < 0) {
        av_frame_free(&f);
        return NULL;
    }
    for (int c = 0; c < 3; c++) {
        int w = c ? 9 : 17, h = c ? 5 : 9;
        if (flipped) {
            f->data[c] += (h - 1) * f->linesize[c];
            f->linesize[c] = -f->linesize[c];
        }
        for (int y = 0; y < h; y++) {
            uint16_t *row = (uint16_t *)(f->data[c] + y * f->linesize[c]);
            for (int x = 0; x < w; x++) {
                unsigned v = (x * 137 + y * 37 + sequence * 241 + c * 11) & 1023;
                row[x] = reference && sequence % 3 == 1 ? v ^ 0x201 : v;
            }
        }
    }
    return f;
}

static int graph_case(int mode, int mismatch)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *inputs[2], *filter, *sink;
    AVFrame *held[5] = { NULL }, *frame = NULL, *out = av_frame_alloc();
    uintptr_t planes[5];
    int result = 1, ret, count = 0;
    char args[160];
    if (!graph || !out) goto done;
    graph->nb_threads = 1;
    for (int i = 0; i < 2; i++) {
        snprintf(args, sizeof(args), "video_size=%dx9:pix_fmt=%d:time_base=1/%d:pixel_aspect=3/2",
                 mismatch && i ? 19 : 17, AV_PIX_FMT_YUV420P10, i ? 50 : 25);
        if (avfilter_graph_create_filter(&inputs[i], avfilter_get_by_name("buffer"), i ? "ref" : "main",
                                         args, NULL, graph) < 0) goto done;
    }
    if (avfilter_graph_create_filter(&filter, avfilter_get_by_name("psnr"), "compare",
                                     "eof_action=pass:repeatlast=0:enable=not(eq(n,2))", NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(inputs[0], 0, filter, 0) < 0 || avfilter_link(inputs[1], 0, filter, 1) < 0 ||
        avfilter_link(filter, 0, sink, 0) < 0) goto done;
    ret = avfilter_graph_config(graph, NULL);
    if (mismatch) {
        printf("config %d\n", ret);
        result = ret != AVERROR(EINVAL);
        goto done;
    }
    if (ret < 0) goto done;
    for (int i = 0; i < 5; i++) {
        if (i < 3) {
            frame = make_frame(1, i, i % 2 == 0);
            if (!frame || av_buffersrc_add_frame(inputs[1], frame) < 0) goto done;
            av_frame_free(&frame);
        }
        frame = make_frame(0, i, i % 2);
        if (!frame) goto done;
        planes[i] = (uintptr_t)frame->data[0];
        if (!(held[i] = av_frame_clone(frame)) || av_buffersrc_add_frame(inputs[0], frame) < 0) goto done;
        av_frame_free(&frame);
    }
    if (av_buffersrc_close(inputs[0], 5, 0) < 0 || av_buffersrc_close(inputs[1], 6, 0) < 0) goto done;
    while ((ret = av_buffersink_get_frame(sink, out)) >= 0) {
        const AVDictionaryEntry *entry = NULL;
        if (count >= 5 || (uintptr_t)out->data[0] != planes[count] || av_dict_count(held[count]->metadata) != 1)
            goto done;
        printf("frame %d %d %"PRId64" %"PRId64" %d\n", mode, count, out->pts, out->duration, out->linesize[0] < 0);
        while ((entry = av_dict_iterate(out->metadata, entry))) printf("%s=%s\n", entry->key, entry->value);
        for (int c = 0; c < 3; c++) {
            int h = c ? 5 : 9, bytes = c ? 18 : 34;
            for (int y = 0; y < h; y++)
                if (memcmp(held[count]->data[c] + y * held[count]->linesize[c], out->data[c] + y * out->linesize[c], bytes)) goto done;
        }
        av_frame_unref(out);
        count++;
    }
    result = !(ret == AVERROR_EOF && count == 5);
done:
    for (int i = 0; i < 5; i++) av_frame_free(&held[i]);
    av_frame_free(&frame);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return result;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    int detected = av_get_cpu_flags();
    if (rows(0)) return 1;
    av_force_cpu_flags(0);
    if (rows(1)) return 1;
    av_force_cpu_flags(detected);
    if (graph_case(0, 1)) return 1;
    for (int i = 0; i < 4; i++)
        if (fesetround(modes[i]) || graph_case(i, 0)) return 1;
    return 0;
}
