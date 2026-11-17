/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FILTER_JOB_H
#define VIVE_FFMPEG_FILTER_JOB_H
#include "libavfilter/avfilter.h"
typedef struct ViveFilterJob {
    AVFilterContext *ctx;
    avfilter_action_func *action;
    void *arg;
    int *results;
} ViveFilterJob;
#endif
