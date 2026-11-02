/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_SGI_VIEW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"

static inline size_t sgi_extent(const VivePlaneView *v)
{
    const size_t stride = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return (v->rows - 1) * stride + v->width;
}

static inline bool sgi_disjoint(const VivePlaneView *v, uint8_t *base, size_t size)
{
    FFViveOverlapView r = ff_vive_overlap_view((const uint8_t *)v->low, sgi_extent(v), base, size);
    return !r.shared || vive_byte_rows_readable((uintptr_t)v->top - v->low, r.before, r.before + r.shared,
                                               r.after, v->width, v->rows, (int64_t)v->stride);
}

static inline bool sgi_error(int value, uint64_t *code)
{
    *code = (int64_t)value;
    return false;
}
