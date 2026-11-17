/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_AVFRAME_SPAN_H
#define VIVE_SWS_AVFRAME_SPAN_H
#include <stdint.h>
#include "libavutil/frame.h"
#include "swscale_plane_span.h"

static inline int vive_plane_span_covers(VivePlaneSpan outer, VivePlaneSpan inner)
{
    return outer.low <= inner.low && (size_t)(inner.low - outer.low) <= outer.len &&
           inner.len <= outer.len - (size_t)(inner.low - outer.low);
}

static inline VivePlaneSpan vive_plane_span_union(VivePlaneSpan a, VivePlaneSpan b)
{
    ptrdiff_t low = a.low < b.low ? a.low : b.low;
    size_t end_a = (size_t)(a.low - low) + a.len, end_b = (size_t)(b.low - low) + b.len;
    return (VivePlaneSpan){ low, end_a > end_b ? end_a : end_b };
}

/* row0 is the origin of this callback's slice. A raw caller guarantees
 * visible rows and the gaps between them. Only a matching AVBufferRef
 * supplies bounds beyond that envelope; it may cover a window of a larger
 * allocation. Never form an unverified pointer at either requested end. */
static inline VivePlaneSpan vive_frame_plane_span(const AVFrame *frame, int plane,
                                                   const uint8_t *row0, VivePlaneSpan guaranteed,
                                                   VivePlaneSpan requested)
{
    AVBufferRef *ref = frame && frame->buf[0] ? av_frame_get_plane_buffer(frame, plane) : NULL;
    if (!ref)
        return guaranteed;
    uintptr_t origin = (uintptr_t)row0, first = (uintptr_t)ref->data;
    if (origin < first || origin - first >= ref->size)
        return guaranteed;
    size_t before = (size_t)(origin - first), after = ref->size - before;
    size_t lead = 0 - (size_t)requested.low, tail = requested.len - lead;
    if (lead > before) lead = before;
    if (tail > after) tail = after;
    return (VivePlaneSpan){ -(ptrdiff_t)lead, lead + tail };
}
#endif
