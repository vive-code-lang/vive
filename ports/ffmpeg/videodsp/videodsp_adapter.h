/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#ifdef VIVE_VIDEO_EDGE_LOCAL
#include VIVE_VIDEO_EDGE_LOCAL
#else
#include "vive_video_edge.h"
#endif

static void ff_vive_video_edge(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                               int w, int h, int x, int y, int width, int height, int shift)
{
    uint64_t left, top, cols, rows;
    av_assert0(vive_video_edge_window(x, y, w, h, width, height, &left, &top, &cols, &rows));
    if (!rows)
        return;
    const ptrdiff_t sr = (ptrdiff_t)(rows - 1) * ss, dr = (ptrdiff_t)(h - 1) * ds;
    const ptrdiff_t sl = FFMIN(sr, 0), dl = FFMIN(dr, 0);
    /* src denotes (x,y), which can lie outside the coded picture. Form the
     * address of the first valid sample before creating its bounded view. */
    uintptr_t first = (uintptr_t)src + (top - (uint64_t)y) * (uintptr_t)ss +
                      ((left - (uint64_t)x) << shift);
    av_assert0(vive_video_edge_copy((const uint8_t *)(first + sl), FFABS(sr) + (cols << shift),
               dst + dl, FFABS(dr) + ((size_t)w << shift), -sl, ss, -dl, ds,
               (uint64_t)x - left, (uint64_t)y - top, w, h, cols, rows, shift));
}

void ff_emulated_edge_mc_8(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                           int w, int h, int x, int y, int width, int height)
{
    ff_vive_video_edge(dst, src, ds, ss, w, h, x, y, width, height, 0);
}

static void ff_emulated_edge_mc_16(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                                   int w, int h, int x, int y, int width, int height)
{
    ff_vive_video_edge(dst, src, ds, ss, w, h, x, y, width, height, 1);
}
