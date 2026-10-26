/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_QOI_FRAME_H
#define VIVE_FFMPEG_QOI_FRAME_H
#include "qoi_vive.h"

typedef struct ViveQOIPlane {
    size_t span, before;
    uint64_t stride, reverse;
} ViveQOIPlane;

/* AVFrame.data[0] addresses logical row zero; Vive's view starts at the
 * lowest address. Row traversal and pixel format conversion stay in Vive. */
static inline bool vive_qoi_plane(int width, int height, int linesize,
                                  int channels, ViveQOIPlane *plane)
{
    if (width <= 0 || height <= 0)
        return false;
    const uint64_t row = (uint64_t)width * channels;
    const uint64_t step = linesize < 0 ? -(int64_t)linesize : (int64_t)linesize;
    const uint64_t tail = (uint64_t)(height - 1) * step;
    if (row > step || tail > SIZE_MAX || row > SIZE_MAX - tail)
        return false;
    *plane = (ViveQOIPlane){ (size_t)(tail + row), linesize < 0 ? (size_t)tail : 0,
                              step, linesize < 0 };
    return true;
}
#endif
