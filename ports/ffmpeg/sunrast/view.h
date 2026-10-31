/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_SUN_VIEW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"

static inline size_t sun_span(const VivePlaneView *v)
{
    return (v->rows - 1) * FFABS((int64_t)v->stride) + v->width;
}

static inline bool sun_disjoint(const VivePlaneView *v, const uint8_t *data, size_t size)
{
    FFViveOverlapView common = ff_vive_overlap_view((const uint8_t *)v->low, sun_span(v), data, size);
    return !common.shared || vive_byte_rows_readable((uintptr_t)v->top - v->low, common.before,
                             common.before + common.shared, common.after, v->width, v->rows, (int64_t)v->stride);
}

static inline bool sun_error(int error, uint64_t *out)
{
    *out = (int64_t)error;
    return false;
}
