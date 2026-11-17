/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RECTANGLE_ADAPTER_H
#define VIVE_FFMPEG_RECTANGLE_ADAPTER_H
#ifdef VIVE_RECTANGLE_LOCAL
#include VIVE_RECTANGLE_LOCAL
#else
#include "vive_rectangle.h"
#endif

/* The caller points at the first logical row. Describe the entire writable
 * window in increasing address order, including reversed or repeated rows. */
static av_always_inline void ff_vive_rectangle(uint8_t *p, int width, int height,
                                               int pitch, uint32_t value, int unit)
{
    int rows = height == 2 ? 2 : height == 1 && width != 16 ? 1 : 4;
    ptrdiff_t last = (ptrdiff_t)(rows - 1) * pitch;
    size_t first = last < 0 ? -last : 0;
    size_t bytes = (last < 0 ? -last : last) + width;
    uint8_t pattern[8];
    int accepted = vive_ff_rectangle_fill(p - first, bytes, pattern, sizeof(pattern),
                                         first, pitch, width, rows, unit, value,
                                         HAVE_BIGENDIAN, HAVE_FAST_64BIT);
    av_assert2(accepted && rows == height);
    (void)accepted;
}
#endif
