/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_KEYS_HOST_H
#define VIVE_FFMPEG_KEYS_HOST_H
#include "libavfilter/avfilter.h"
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "vive_video_keys.h"

enum ViveKeyMode { VKEY_RGB, VKEY_RGB_HOLD, VKEY_CHROMA, VKEY_CHROMA_HOLD };
typedef struct ViveKeyOptions {
    enum ViveKeyMode mode;
    int depth, hs, vs;
    uint32_t rgba, mapping, similarity, blend;
    uint16_t u, v;
} ViveKeyOptions;
int ff_vive_color_keys_frame(AVFilterLink *link, AVFrame *frame, const ViveKeyOptions *options);
#endif
