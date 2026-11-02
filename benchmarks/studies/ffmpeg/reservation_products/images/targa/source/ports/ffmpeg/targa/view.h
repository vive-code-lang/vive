/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_TGA_VIEW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"

static inline bool tga_disjoint(const VivePlaneView *v, const uint8_t *data, size_t bytes)
{
    size_t pitch = FFABS((int64_t)v->stride);
    FFViveOverlapView overlap = ff_vive_overlap_view((const uint8_t *)v->low,
                                (v->rows - 1) * pitch + v->width, data, bytes);
    return !overlap.shared || vive_byte_rows_readable((uintptr_t)v->top - v->low, overlap.before,
                       overlap.before + overlap.shared, overlap.after, v->width, v->rows, (int64_t)v->stride);
}

static inline bool tga_error(int error, uint64_t *out)
{
    *out = (int64_t)error;
    return false;
}
