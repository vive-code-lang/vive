/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_VK_GRAPH_COPY_H
#define VIVE_SWSCALE_VK_GRAPH_COPY_H
#include "libswscale/graph.h"
#include "libswscale/ops.h"
int ff_vive_sws_vk_copy_pass(SwsGraph *graph, const SwsFormat *dst, const SwsOpList *ops,
                             SwsPass *input, SwsPass **output);
int ff_vive_sws_vk_result(SwsContext *ctx);
#endif
