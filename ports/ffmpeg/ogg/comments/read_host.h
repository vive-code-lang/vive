/* SPDX-License-Identifier: MIT */
#include "read_abi.h"

typedef struct VorbisCommentRead {
    AVFormatContext *format;
    AVStream *stream;
    AVDictionary **metadata;
    uint8_t *picture;
} VorbisCommentRead;

static VorbisCommentRead *vc_read(uint64_t job) { return (VorbisCommentRead *)(uintptr_t)job; }

bool ff_vive_vcr_chapter(uint64_t job, uint64_t id, uint64_t start)
{
    avpriv_new_chapter(vc_read(job)->format, (int64_t)id, (AVRational){1, 1000},
                       (int64_t)start, AV_NOPTS_VALUE, NULL);
    return true;
}

bool ff_vive_vcr_chapters(uint64_t job, uint64_t *count)
{
    *count = vc_read(job)->format->nb_chapters;
    return true;
}

bool ff_vive_vcr_id(uint64_t job, uint64_t index, uint64_t *id)
{
    *id = vc_read(job)->format->chapters[index]->id;
    return true;
}

bool ff_vive_vcr_title(uint64_t job, uint64_t index, const uint8_t *value, size_t n)
{
    av_dict_set(&vc_read(job)->format->chapters[index]->metadata, "title", (const char *)value, 0);
    return true;
}

bool ff_vive_vcr_exists(uint64_t job, const uint8_t *key, size_t n, uint64_t *found)
{
    *found = av_dict_get(*vc_read(job)->metadata, (const char *)key, NULL, 0) != NULL;
    return true;
}

bool ff_vive_vcr_separate(uint64_t job, const uint8_t *key, size_t n)
{
    av_dict_set(vc_read(job)->metadata, (const char *)key, ";", AV_DICT_APPEND);
    return true;
}

bool ff_vive_vcr_append(uint64_t job, const uint8_t *key, size_t key_size,
                        const uint8_t *value, size_t value_size)
{
    av_dict_set(vc_read(job)->metadata, (const char *)key, (const char *)value, AV_DICT_APPEND);
    return true;
}

bool ff_vive_vcr_alloc(uint64_t job, uint64_t capacity, uint64_t *ok)
{
    VorbisCommentRead *r = vc_read(job);
    r->picture = av_malloc(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    *ok = r->picture != NULL;
    return true;
}

bool ff_vive_vcr_b64(uint64_t job, const uint8_t *value, size_t n, uint64_t capacity, uint64_t *result)
{
    *result = (int64_t)av_base64_decode(vc_read(job)->picture, (const char *)value, capacity);
    return true;
}

bool ff_vive_vcr_picture(uint64_t job, uint64_t length, uint64_t *result)
{
    VorbisCommentRead *r = vc_read(job);
    *result = (int64_t)ff_flac_parse_picture(r->format, &r->picture, length, 0);
    return true;
}

bool ff_vive_vcr_free(uint64_t job)
{
    av_freep(&vc_read(job)->picture);
    return true;
}

bool ff_vive_vcr_picture_log(uint64_t job, uint64_t allocation)
{
    av_log(vc_read(job)->format, AV_LOG_WARNING, "%s", allocation ?
           "out-of-memory error. Skipping cover art block.\n" : "Failed to parse cover art block.\n");
    return true;
}

bool ff_vive_vcr_left(uint64_t job, uint64_t size)
{
    av_log(vc_read(job)->format, AV_LOG_INFO, "%td bytes of comment header remain\n", (ptrdiff_t)size);
    return true;
}

bool ff_vive_vcr_missing(uint64_t job, uint64_t count)
{
    av_log(vc_read(job)->format, AV_LOG_INFO, "truncated comment header, %i comments not found\n", (int)count);
    return true;
}

bool ff_vive_vcr_convert(uint64_t job)
{
    ff_metadata_conv(vc_read(job)->metadata, NULL, ff_vorbiscomment_metadata_conv);
    return true;
}

bool ff_vive_vcr_event(uint64_t job)
{
    vc_read(job)->stream->event_flags |= AVSTREAM_EVENT_FLAG_METADATA_UPDATED;
    return true;
}

int ff_vorbis_comment(AVFormatContext *s, AVDictionary **m, const uint8_t *buf, int size,
                      int parse_picture)
{
    VorbisCommentRead r = { .format = s, .metadata = m };
    uint64_t updates;
    size_t extent = size < 0 ? 0 : (size_t)size + 1;
    return vive_vorbis_comments_read((uintptr_t)&r, (uint8_t *)buf, extent, parse_picture, &updates)
           ? (int)updates : AVERROR_INVALIDDATA;
}

int ff_vorbis_stream_comment(AVFormatContext *s, AVStream *st, const uint8_t *buf, int size)
{
    VorbisCommentRead r = { .format = s, .stream = st, .metadata = &st->metadata };
    uint64_t updates;
    size_t extent = size < 0 ? 0 : (size_t)size + 1;
    return vive_vorbis_comments_stream((uintptr_t)&r, (uint8_t *)buf, extent, &updates)
           ? (int)updates : AVERROR_INVALIDDATA;
}
