/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_id3.h>
#include "libavutil/avassert.h"

static AVFormatContext *id3v1_context(uint64_t job) { return (AVFormatContext *)(uintptr_t)job; }

bool ff_vive_id3v1_tell(uint64_t job, uint64_t *position)
{
    *position = avio_tell(id3v1_context(job)->pb);
    return true;
}

bool ff_vive_id3v1_size(uint64_t job, uint64_t *size)
{
    *size = avio_size(id3v1_context(job)->pb);
    return true;
}

bool ff_vive_id3v1_seek(uint64_t job, uint64_t position)
{
    avio_seek(id3v1_context(job)->pb, position, SEEK_SET);
    return true;
}

bool ff_vive_id3v1_bytes(uint64_t job, uint8_t *tag, size_t size, uint64_t *count)
{
    *count = avio_read(id3v1_context(job)->pb, tag, size);
    return true;
}

bool ff_vive_id3v1_text(uint64_t job, uint64_t field, uint64_t start, uint64_t len, uint8_t *tag, size_t size)
{
    static const char *const keys[] = { "title", "artist", "album", "date", "comment" };
    char value[31];
    memcpy(value, tag + start, len);
    value[len] = 0;
    av_dict_set(&id3v1_context(job)->metadata, keys[field], value, 0);
    return true;
}

bool ff_vive_id3v1_track(uint64_t job, uint64_t track)
{
    av_dict_set_int(&id3v1_context(job)->metadata, "track", track, 0);
    return true;
}

bool ff_vive_id3v1_genre(uint64_t job, uint64_t genre)
{
    av_dict_set(&id3v1_context(job)->metadata, "genre", ff_id3v1_genre_str[genre], 0);
    return true;
}

void ff_id3v1_read(AVFormatContext *s)
{
    uint8_t tag[ID3v1_TAG_SIZE];
    av_assert0(vive_id3v1_read((uintptr_t)s, s->pb->seekable & AVIO_SEEKABLE_NORMAL,
                              ID3v1_GENRE_MAX, tag, sizeof(tag)));
}
