/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in pinned matroskadec.c immediately before matroska_read_seek. */
#include "mkv_seek.h"

bool mkv_seek_entry(uint64_t stream, uint64_t i, uint64_t *stamp, uint64_t *key, uint64_t *discard)
{
    const FFStream *s = (const void *)(uintptr_t)stream;
    const AVIndexEntry *entry = &s->index_entries[i];
    *stamp = entry->timestamp;
    *key = !!(entry->flags & AVINDEX_KEYFRAME);
    *discard = !!(entry->flags & AVINDEX_DISCARD_FRAME);
    return true;
}

static int matroska_index_seek(AVStream *st, int64_t timestamp, int flags)
{
    const FFStream *s = cffstream(st);
    uint64_t index, native;
    if (!vive_mkv_seek_index((uintptr_t)s, s->nb_index_entries, timestamp,
                             !!(flags & AVSEEK_FLAG_BACKWARD), !!(flags & AVSEEK_FLAG_ANY),
                             &index, &native))
        return -1;
    if (native)
        return av_index_search_timestamp(st, timestamp, flags);
    return index == UINT64_MAX ? -1 : (int)index;
}

typedef struct {
    MatroskaDemuxContext *demux;
    AVStream *stream;
    int flags;
} ViveMatroskaSeek;

bool mkv_seek_probe(uint64_t host, uint64_t timestamp, uint64_t *index, uint64_t *count)
{
    ViveMatroskaSeek *seek = (void *)(uintptr_t)host;
    *index = matroska_index_seek(seek->stream, timestamp, seek->flags);
    *count = cffstream(seek->stream)->nb_index_entries;
    return true;
}

bool mkv_seek_rewind(uint64_t host)
{
    ViveMatroskaSeek *seek = (void *)(uintptr_t)host;
    const FFStream *stream = cffstream(seek->stream);
    matroska_reset_status(seek->demux, 0, stream->index_entries[stream->nb_index_entries - 1].pos);
    return true;
}

bool mkv_seek_pump(uint64_t host)
{
    ViveMatroskaSeek *seek = (void *)(uintptr_t)host;
    matroska_clear_queue(seek->demux);
    return matroska_parse_cluster(seek->demux) >= 0;
}
