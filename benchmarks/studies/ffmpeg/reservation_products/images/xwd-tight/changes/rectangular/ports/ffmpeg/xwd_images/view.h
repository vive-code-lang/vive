/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_XWD_VIEW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"

static inline size_t xwd_extent(const VivePlaneView *v)
{
    const size_t stride = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return (v->rows - 1) * stride + v->width;
}

static inline bool xwd_disjoint(const VivePlaneView *v, uint8_t *base, size_t size)
{
    FFViveOverlapView r = ff_vive_overlap_view((const uint8_t *)v->low, xwd_extent(v), base, size);
    return !r.shared || vive_byte_rows_readable((uintptr_t)v->top - v->low, r.before, r.before + r.shared,
                                               r.after, v->width, v->rows, (int64_t)v->stride);
}

/* A bounding span can include unread row gaps. Use the rectangular export
 * only for disjoint spans. The per-row path still accepts storage in a gap. */
static inline bool xwd_blit(const uint8_t *src, size_t slen, size_t first, int64_t spitch,
                            uint8_t *dst, size_t dlen, size_t start, int64_t dpitch,
                            size_t width, size_t rows)
{
    if (ff_vive_overlap_view(src, slen, dst, dlen).shared)
        return false;
    return vive_byte_blit_rows(src, slen, dst, dlen, first, spitch, start, dpitch, width, rows);
}

static inline bool xwd_error(int value, uint64_t *code)
{
    *code = (int64_t)value;
    return false;
}

static const enum AVPixelFormat xwd_formats[] = {
    AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8,
    AV_PIX_FMT_RGB8, AV_PIX_FMT_BGR8, AV_PIX_FMT_RGB4_BYTE, AV_PIX_FMT_BGR4_BYTE,
    AV_PIX_FMT_RGB555LE, AV_PIX_FMT_RGB555BE, AV_PIX_FMT_BGR555LE, AV_PIX_FMT_BGR555BE,
    AV_PIX_FMT_RGB565LE, AV_PIX_FMT_RGB565BE, AV_PIX_FMT_BGR565LE, AV_PIX_FMT_BGR565BE,
    AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB24, AV_PIX_FMT_BGRA, AV_PIX_FMT_ARGB, AV_PIX_FMT_RGBA, AV_PIX_FMT_ABGR
};
