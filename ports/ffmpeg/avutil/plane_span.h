/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_PLANE_SPAN_H
#define VIVE_SWS_PLANE_SPAN_H
#include <stddef.h>

/* An FFmpeg plane points to logical row zero. A Surface view starts at the
 * lowest address it can borrow, independently of the sign of the pitch. */
typedef struct VivePlaneSpan {
    ptrdiff_t low;
    size_t len;
} VivePlaneSpan;

static inline VivePlaneSpan vive_plane_span(int rows, ptrdiff_t stride, size_t active)
{
    ptrdiff_t last = (ptrdiff_t)(rows - 1) * stride;
    return (VivePlaneSpan){last < 0 ? last : 0, active + (size_t)(last < 0 ? -last : last)};
}
#endif
