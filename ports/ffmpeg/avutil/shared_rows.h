/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SHARED_ROWS_H
#define VIVE_FFMPEG_SHARED_ROWS_H

#include <stdbool.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "overlap_view.h"

/* Map overlapping planes and coefficient tables into one checked address space.
 * Distinct allocations are placed next to each other. Identical native bytes
 * have identical offsets, even when several output planes overlap. */
typedef struct FFViveSharedRows {
    FFViveBlockSpan *plane;
    unsigned count;
    uint8_t *data;
    size_t len;
    int owned;
} FFViveSharedRows;

static inline int ff_vive_shared_rows_init(FFViveSharedRows *rows, FFViveBlockSpan plane[],
                                          unsigned order[], unsigned count, unsigned writable)
{
    *rows = (FFViveSharedRows){ .plane = plane, .count = count,
                               .len = ff_vive_place_ranges(plane, order, count) };
    for (unsigned i = 0; i < rows->count; i++) {
        if ((writable & (1u << i)) && rows->plane[i].size == rows->len) {
            rows->data = (uint8_t *)rows->plane[i].address;
            return 0;
        }
    }
    rows->data = av_malloc(rows->len);
    if (!rows->data)
        return AVERROR(ENOMEM);
    rows->owned = 1;
    for (unsigned i = 0; i < rows->count; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if (span.size)
            memcpy(rows->data + span.at, span.address, span.size);
    }
    return 0;
}

#define ff_vive_shared_rows_open(rows, planes, writable) \
    ff_vive_shared_rows_init(rows, planes, (unsigned[FF_ARRAY_ELEMS(planes)]){0}, \
                             FF_ARRAY_ELEMS(planes), writable)

/* Overlapping outputs contain the same final values in the shared arena,
 * so their publication order does not change the result. */
static inline void ff_vive_shared_rows_close(FFViveSharedRows *rows, unsigned writable)
{
    if (!rows->owned)
        return;
    for (unsigned i = 0; i < rows->count; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if ((writable & (1u << i)) && span.size)
            memcpy((uint8_t *)span.address, rows->data + span.at, span.size);
    }
    av_free(rows->data);
}

/* A void media callback can continue in place if it cannot allocate the
 * compact arena. Resolve the same offsets through their native permissions. */
static inline bool ff_vive_shared_rows_read(const FFViveSharedRows *rows, uint64_t at, uint64_t *value)
{
    for (unsigned i = 0; i < rows->count; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if (at >= span.at && at - span.at < span.size) {
            *value = span.address[at - span.at];
            return true;
        }
    }
    return false;
}

static inline bool ff_vive_shared_rows_write(FFViveSharedRows *rows, unsigned writable,
                                            uint64_t at, uint8_t value)
{
    for (unsigned i = 0; i < rows->count; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if ((writable & (1u << i)) && at >= span.at && at - span.at < span.size) {
            ((uint8_t *)span.address)[at - span.at] = value;
            return true;
        }
    }
    return false;
}

#endif
