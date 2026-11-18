/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_graph_driver.h"

#define VGD_W(x) ((uint64_t)(uintptr_t)(x))
#define VGD_P(type, x) ((type *)(uintptr_t)(x))
#define VGD_RESULT(root, ...) do {                                           \
    uint64_t result;                                                         \
    av_assert0(vive_gd_##root(__VA_ARGS__, &result));                        \
    return (int)result;                                                      \
} while (0)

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
    AVBPrint unresolved;
} VGDQuery;
