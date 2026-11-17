/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/filters.h"
#include "libavutil/mem.h"

static void observe_free(void *opaque, uint8_t *data)
{
    (*(int *)opaque)++;
}

/* Invoke the registered pad directly to fail only its queue growth allocation.
 * Keep a reference counter for the refused frame and for every retained frame. */
int main(void)
{
    enum { N = 512 };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *filter = NULL;
    AVFrame *frames[N] = { 0 };
    int freed[N] = { 0 };
    int refused = -1;
    if (!graph || avfilter_graph_create_filter(&filter, avfilter_get_by_name("areverse"),
                                               "areverse", NULL, NULL, graph) < 0)
        return 1;
    AVFilterLink link = { .dst = filter };
    for (int i = 0; i < N; i++) {
        frames[i] = av_frame_alloc();
        if (!frames[i])
            return 1;
        frames[i]->buf[0] = av_buffer_create((uint8_t *)&freed[i], 1, observe_free, &freed[i], 0);
        if (!frames[i]->buf[0])
            return 1;
    }
    av_max_alloc(1);
    for (int i = 0; i < N; i++) {
        int ret = filter->input_pads[0].filter_frame(&link, frames[i]);
        if (ret == AVERROR(ENOMEM)) {
            refused = i;
            break;
        }
        if (ret != 0 || freed[i])
            return 1;
        frames[i] = NULL;
    }
    av_max_alloc(INT_MAX);
    if (refused < 1)
        return 1;
    int dropped = freed[refused];
    if (dropped)
        frames[refused] = NULL;
    for (int i = refused; i < N; i++)
        av_frame_free(&frames[i]);
    avfilter_graph_free(&graph);
    for (int i = 0; i < N; i++)
        if (freed[i] != 1)
            return 1;
    printf("%d retained frames released and refused frame %s\n", refused,
           dropped ? "released by filter" : "required caller cleanup");
    return dropped ? 0 : 2;
}
