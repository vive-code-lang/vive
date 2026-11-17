/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_LAYOUT_ORDER_H
#define VIVE_SWS_LAYOUT_ORDER_H
#include "libavutil/intreadwrite.h"

typedef struct SwsWordSource {
    const uint8_t *at;
    int pitch, step, bytes, plane, big;
    uintptr_t first, end;
} SwsWordSource;

typedef struct SwsWordTarget {
    uint8_t *at;
    int pitch, step, bytes, plane, big;
    uintptr_t first, end;
} SwsWordTarget;

typedef struct SwsWordImage {
    /* R/G/B/A in stream order, or Y/U/V. Entry 4 is a packed 32-bit pixel. */
    SwsWordSource src[5];
    SwsWordTarget dst[5];
} SwsWordImage;

static inline void sws_layout_bounds(const uint8_t *base, int pitch, int step, int bytes, int w, int h,
                              uintptr_t *first, uintptr_t *end)
{
    if (!w || !h) return;
    VivePlaneSpan span = vive_plane_span(h, pitch, (size_t)(w - 1) * step + bytes);
    *first = (uintptr_t)(base + span.low);
    *end = *first + span.len;
}

static bool sws_layout_shared(const SwsWordImage *image)
{
    for (int k = 0; k < 4; k++) {
        const SwsWordTarget *target = &image->dst[k];
        for (int i = 0; i < 4; i++) {
            const SwsWordSource *source = &image->src[i];
            if (source->first < target->end && target->first < source->end)
                return true;
            const SwsWordTarget *other = &image->dst[i];
            if (i < k && other->plane != target->plane &&
                other->first < target->end && target->first < other->end)
                return true;
        }
    }
    return false;
}
#endif
