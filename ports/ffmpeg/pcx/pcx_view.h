/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_PCX_VIEW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"

static inline FFViveOverlapView pcx_split_plane(const VivePlaneView *v, uint8_t *base, size_t size)
{
    size_t step = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return ff_vive_overlap_view((const uint8_t *)v->low, (v->rows - 1) * step + v->width, base, size);
}

static inline bool pcx_plane_disjoint(const VivePlaneView *v, uint8_t *base, size_t size)
{
    FFViveOverlapView r = pcx_split_plane(v, base, size);
    return !r.shared || vive_byte_rows_readable((uintptr_t)v->top - v->low, r.before, r.before + r.shared,
                                               r.after, v->width, v->rows, v->stride);
}

static inline bool pcx_error(int value, uint64_t *code)
{
    *code = (int64_t)value;
    return false;
}
