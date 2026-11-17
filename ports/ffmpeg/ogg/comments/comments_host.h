/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "comments_abi.h"

typedef struct ViveVorbisComments {
    AVIOContext *io;
    AVChapter **chapters;
} ViveVorbisComments;

static ViveVorbisComments *vc_state(uint64_t job)
{
    return (ViveVorbisComments *)(uintptr_t)job;
}

bool ff_vive_vc_count(uint64_t dictionary, uint64_t *entries)
{
    *entries = av_dict_count((const AVDictionary *)(uintptr_t)dictionary);
    return true;
}

bool ff_vive_vc_next(uint64_t dictionary, uint64_t previous, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate((const AVDictionary *)(uintptr_t)dictionary,
                                        (const AVDictionaryEntry *)(uintptr_t)previous);
    return true;
}

bool ff_vive_vc_emit(uint64_t job, uint64_t entry, const uint8_t *prefix,
                     size_t n, uint64_t *status)
{
    const AVDictionaryEntry *e = (const AVDictionaryEntry *)(uintptr_t)entry;
    return vive_vorbis_comments_tag(job, prefix, n, (const uint8_t *)e->key,
                                    strlen(e->key), (const uint8_t *)e->value,
                                    strlen(e->value), status);
}

bool ff_vive_vc_chapter(uint64_t job, uint64_t i, uint64_t *dictionary,
                        uint64_t *start, uint64_t *numerator, uint64_t *denominator)
{
    const AVChapter *c = vc_state(job)->chapters[i];
    *dictionary = (uintptr_t)c->metadata;
    *start = c->start;
    *numerator = (int64_t)c->time_base.num;
    *denominator = (int64_t)c->time_base.den;
    return true;
}

bool ff_vive_vc_u32(uint64_t job, uint64_t field)
{
    avio_wl32(vc_state(job)->io, field);
    return true;
}

bool ff_vive_vc_data(uint64_t job, const uint8_t *data, size_t size)
{
    avio_write(vc_state(job)->io, data, size);
    return true;
}

bool ff_vive_vc_open(uint64_t job, uint64_t *status)
{
    *status = (int64_t)ffio_open_null_buf(&vc_state(job)->io);
    return true;
}

bool ff_vive_vc_close(uint64_t job, uint64_t *size)
{
    *size = (int64_t)ffio_close_null_buf(vc_state(job)->io);
    return true;
}

int ff_vorbiscomment_length(const AVDictionary *m, const char *vendor,
                            AVChapter **chapters, unsigned nb_chapters)
{
    ViveVorbisComments job = { .chapters = chapters };
    uint8_t clock[64];
    uint64_t status;
    return vive_vorbis_comments_length((uintptr_t)&job, (const uint8_t *)vendor, strlen(vendor),
                                       clock, sizeof(clock), (uintptr_t)m, nb_chapters, &status)
           ? (int)status : AVERROR_EXTERNAL;
}

int ff_vorbiscomment_write(AVIOContext *pb, const AVDictionary *m, const char *vendor,
                           AVChapter **chapters, unsigned nb_chapters)
{
    ViveVorbisComments job = { .io = pb, .chapters = chapters };
    uint8_t clock[64];
    uint64_t status;
    return vive_vorbis_comments_write((uintptr_t)&job, (const uint8_t *)vendor, strlen(vendor),
                                      clock, sizeof(clock), (uintptr_t)m, nb_chapters, &status)
           ? (int)status : AVERROR_EXTERNAL;
}
