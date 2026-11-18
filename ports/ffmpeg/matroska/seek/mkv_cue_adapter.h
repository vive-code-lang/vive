/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MATROSKA_CUE_ADAPTER_H
#define VIVE_MATROSKA_CUE_ADAPTER_H
#include "mkv_seek.h"

/* Peek before consuming. The original nested reader handles extension IDs,
 * split buffers, invalid wire data and allocation failures at their source. */
static int matroska_buffered_cue(MatroskaDemuxContext *demux, int64_t start,
                                 uint64_t length, MatroskaIndex *point)
{
    AVIOContext *pb = demux->ctx->pb;
    MatroskaIndexPos *positions = NULL;
    unsigned capacity = 0;
    uint64_t stamp, count, last, cursor = 0;
    const uint8_t *bytes = pb->buf_ptr;

    if (length > pb->buf_end - bytes || pb->error || pb->eof_reached ||
        demux->num_levels > EBML_MAX_DEPTH - 2 ||
        !vive_mkv_cue_measure(bytes, length, &stamp, &count, &last))
        return 0;

    if (count) {
        if (count >= UINT_MAX / sizeof(*positions) ||
            !(positions = av_fast_realloc(NULL, &capacity, count * sizeof(*positions))))
            return 0;
        for (unsigned i = 0; i < count; i++) {
            uint64_t relative, block;
            if (!vive_mkv_cue_next(bytes, length, cursor, &cursor, &positions[i].track,
                                   &positions[i].pos, &relative, &block)) {
                av_free(positions);
                return 0;
            }
        }
    }
    point->time = stamp;
    point->pos.elem = positions;
    point->pos.nb_elem = count;
    point->pos.alloc_elem_size = capacity;
    if (last != UINT64_MAX)
        demux->resync_pos = start + last;
    pb->buf_ptr += length;
    return 1;
}

#endif
