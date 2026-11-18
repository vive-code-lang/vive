/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_graph_driver.h"

#define VGD_W(x) ((uint64_t)(uintptr_t)(x))
#define VGD_P(type, x) ((type *)(uintptr_t)(x))
typedef struct VGDCallbackArgs {
    AVFilterFormatsConfig *local[2][64];
    AVFilterFormatsConfig **args[2], **dynamic[2];
} VGDCallbackArgs;

typedef struct VGDQuery {
    AVFilterGraph *graph;
    void *log;
    const AVFilterFormatsMerger *reasons[4];
    const char *names[4], *options[4];
    AVFilterContext *converters[4];
    VGDCallbackArgs args;
    AVBPrint unresolved;
} VGDQuery;

#include "graph_driver_host.h"

int avfilter_graph_config(AVFilterGraph *g, void *log)
{
    VGDQuery job = { .graph = g, .log = log };
    uint64_t rc;
    av_assert0(vive_gd_configure(VGD_W(&job), VGD_W(g), VGD_W(log),
                                 AVERROR(EAGAIN), AVERROR(EINVAL), AVERROR(ENOMEM),
                                 AVERROR(ENOSYS), AVERROR(EIO), &rc));
    return rc;
}
