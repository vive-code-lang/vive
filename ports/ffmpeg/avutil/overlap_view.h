/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OVERLAP_VIEW_H
#define VIVE_FFMPEG_OVERLAP_VIEW_H
#include <stddef.h>
#include <stdint.h>
#include "libavutil/common.h"

typedef struct FFViveOverlapView {
    const uint8_t *prefix, *suffix;
    size_t before, middle, shared, after;
} FFViveOverlapView;

/* Leave overlapping bytes in their concrete writable destination. Only
 * bytes outside that destination cross the export as separate read loans. */
static inline FFViveOverlapView ff_vive_overlap_view(const uint8_t *src, size_t size,
                                      uint8_t *dst, size_t capacity)
{
    FFViveOverlapView v = { .prefix = src, .before = size };
    uintptr_t a = (uintptr_t)src, b = (uintptr_t)dst;
    if (!size || !capacity)
        return v;
    if (a >= b) {
        if (a - b >= capacity)
            return v;
        v.before = 0;
        v.middle = a - b;
    } else {
        if (b - a >= size)
            return v;
        v.before = b - a;
    }
    v.shared = FFMIN(size - v.before, capacity - v.middle);
    v.after = size - v.before - v.shared;
    if (v.after)
        v.suffix = src + v.before + v.shared;
    return v;
}

/* An aliased write can replace the C string's original NUL. Include the
 * entire overlapping output range so any subsequent tail reads are disjoint
 * from the write loan. length excludes the NUL. */
static inline FFViveOverlapView ff_vive_overlap_cstring(const uint8_t *src, size_t length,
                                            uint8_t *dst, size_t room, uintptr_t *tail)
{
    FFViveOverlapView v = ff_vive_overlap_view(src, length + 1, dst, room);
    if (v.shared && !v.after)
        v.shared = room - v.middle;
    *tail = (uintptr_t)src + v.before + v.shared + v.after;
    return v;
}

typedef struct FFViveBlockSpan {
    const uint8_t *address;
    size_t size, at;
} FFViveBlockSpan;

/* Assign compact offsets to the union of the supplied ranges. Bytes at the
 * same native address get the same checked place. */
static inline size_t ff_vive_place_ranges(FFViveBlockSpan span[], unsigned order[], unsigned count)
{
    uintptr_t end = 0;
    size_t used = 0;
    for (unsigned i = 0; i < count; i++) {
        unsigned j = i;
        while (j && (uintptr_t)span[order[j - 1]].address > (uintptr_t)span[i].address) {
            order[j] = order[j - 1];
            j--;
        }
        order[j] = i;
    }
    for (unsigned i = 0; i < count; i++) {
        FFViveBlockSpan *s = &span[order[i]];
        uintptr_t start = (uintptr_t)s->address;
        if (!s->size)
            continue;
        s->at = start < end ? used - (end - start) : used;
        used = FFMAX(used, s->at + s->size);
        end = FFMAX(end, start + s->size);
    }
    return used;
}

static inline size_t ff_vive_place_block(FFViveBlockSpan span[4])
{
    unsigned order[4];
    return ff_vive_place_ranges(span, order, 4);
}

#endif
