/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "index_abi.h"

typedef struct SeekIndexStorage {
    AVIndexEntry **entries;
    int *count;
    unsigned *capacity;
} SeekIndexStorage;

static AVIndexEntry *seek_index_view(uint64_t view)
{
    return (AVIndexEntry *)(uintptr_t)view;
}

bool ff_vive_seek_ix_mark(uint64_t view, uint64_t ordinal, uint64_t *timestamp, uint64_t *flags)
{
    const AVIndexEntry *entry = seek_index_view(view) + ordinal;
    *timestamp = entry->timestamp;
    *flags = entry->flags;
    return true;
}

bool ff_vive_seek_ix_existing(uint64_t view, uint64_t ordinal, uint64_t *position,
                              uint64_t *timestamp, uint64_t *distance)
{
    const AVIndexEntry *entry = seek_index_view(view) + ordinal;
    *position = entry->pos;
    *timestamp = entry->timestamp;
    *distance = entry->min_distance;
    return true;
}

bool ff_vive_seek_ix_reserve(uint64_t owner, uint64_t count, uint64_t *view)
{
    SeekIndexStorage *index = (SeekIndexStorage *)(uintptr_t)owner;
    AVIndexEntry *entries = av_fast_realloc(*index->entries, index->capacity, count * sizeof(*entries));
    *view = (uintptr_t)entries;
    if (entries)
        *index->entries = entries;
    return true;
}

bool ff_vive_seek_ix_open_slot(uint64_t owner, uint64_t view, uint64_t ordinal,
                               uint64_t count, uint64_t timestamp)
{
    SeekIndexStorage *index = (SeekIndexStorage *)(uintptr_t)owner;
    AVIndexEntry *entries = seek_index_view(view);
    if (ordinal < count)
        memmove(entries + ordinal + 1, entries + ordinal, (count - ordinal) * sizeof(*entries));
    *index->count = count + 1;
    if (ordinal == count)
        av_assert0(!ordinal || entries[ordinal - 1].timestamp < (int64_t)timestamp);
    return true;
}

bool ff_vive_seek_ix_write(uint64_t view, uint64_t ordinal, uint64_t position, uint64_t timestamp,
                           uint64_t size, uint64_t distance, uint64_t flags)
{
    AVIndexEntry *entry = seek_index_view(view) + ordinal;
    entry->pos = position;
    entry->timestamp = timestamp;
    entry->min_distance = distance;
    entry->size = size;
    entry->flags = flags;
    return true;
}

bool ff_vive_seek_ix_copy(uint64_t view, uint64_t to, uint64_t from)
{
    AVIndexEntry *entries = seek_index_view(view);
    entries[to] = entries[from];
    return true;
}

void ff_reduce_index(AVFormatContext *s, int stream_index)
{
    FFStream *stream = ffstream(s->streams[stream_index]);
    uint64_t kept;
    if (vive_seek_index_reduce((uintptr_t)stream->index_entries, stream->nb_index_entries,
                               s->max_index_size / sizeof(AVIndexEntry), &kept))
        stream->nb_index_entries = kept;
}

int ff_add_index_entry(AVIndexEntry **entries, int *count, unsigned *capacity, int64_t pos,
                       int64_t timestamp, int size, int distance, int flags)
{
    SeekIndexStorage storage = { entries, count, capacity };
    uint64_t ordinal;
    return vive_seek_index_add((uintptr_t)&storage, (unsigned)*count, UINT_MAX / sizeof(AVIndexEntry),
                               pos, timestamp, size, distance, flags, AVERROR(EINVAL), &ordinal)
           ? (int)ordinal : AVERROR_INVALIDDATA;
}

int av_add_index_entry(AVStream *st, int64_t pos, int64_t timestamp, int size, int distance, int flags)
{
    FFStream *stream = ffstream(st);
    return ff_add_index_entry(&stream->index_entries, &stream->nb_index_entries,
                              &stream->index_entries_allocated_size, pos, ff_wrap_timestamp(st, timestamp),
                              size, distance, flags);
}

int ff_index_search_timestamp(const AVIndexEntry *entries, int count, int64_t wanted, int flags)
{
    uint64_t result;
    return vive_seek_index_find((uintptr_t)entries, count, wanted, flags, &result) ? (int)result : -1;
}

int av_index_search_timestamp(AVStream *st, int64_t wanted, int flags)
{
    const FFStream *stream = cffstream(st);
    return ff_index_search_timestamp(stream->index_entries, stream->nb_index_entries, wanted, flags);
}

int avformat_index_get_entries_count(const AVStream *st)
{
    return cffstream(st)->nb_index_entries;
}

const AVIndexEntry *avformat_index_get_entry(AVStream *st, int ordinal)
{
    const FFStream *stream = cffstream(st);
    return vive_seek_index_entry(stream->nb_index_entries, ordinal) ? stream->index_entries + ordinal : NULL;
}

const AVIndexEntry *avformat_index_get_entry_from_timestamp(AVStream *st, int64_t wanted, int flags)
{
    return avformat_index_get_entry(st, av_index_search_timestamp(st, wanted, flags));
}
