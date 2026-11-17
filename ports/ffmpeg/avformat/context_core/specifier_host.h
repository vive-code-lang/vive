/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "specifier_abi.h"

static const AVStream *fsp_st(uint64_t p) { return (const AVStream *)(uintptr_t)p; }
static const AVFormatContext *fsp_ctx(uint64_t p) { return (const AVFormatContext *)(uintptr_t)p; }
static const AVStreamGroup *fsp_group(uint64_t p) { return (const AVStreamGroup *)(uintptr_t)p; }

bool ff_vive_fsp_index(uint64_t stream, uint64_t *index)
{
    *index = fsp_st(stream)->index;
    return true;
}

bool ff_vive_fsp_id(uint64_t stream, uint64_t *id)
{
    *id = fsp_st(stream)->id;
    return true;
}

bool ff_vive_fsp_type(uint64_t stream, uint64_t *media, uint64_t *disposition)
{
    const AVStream *st = fsp_st(stream);
    *media = st->codecpar->codec_type;
    *disposition = st->disposition;
    return true;
}

bool ff_vive_fsp_params(uint64_t stream, uint64_t *media, uint64_t *codec, uint64_t *format,
                        uint64_t *rate, uint64_t *channels, uint64_t *width, uint64_t *height)
{
    const AVCodecParameters *p = fsp_st(stream)->codecpar;
    *media = p->codec_type;
    *codec = p->codec_id;
    *format = p->format;
    *rate = p->sample_rate;
    *channels = p->ch_layout.nb_channels;
    *width = p->width;
    *height = p->height;
    return true;
}

bool ff_vive_fsp_group_count(uint64_t ctx, uint64_t *n)
{
    *n = fsp_ctx(ctx)->nb_stream_groups;
    return true;
}

bool ff_vive_fsp_group(uint64_t ctx, uint64_t index, uint64_t *handle)
{
    *handle = (uintptr_t)fsp_ctx(ctx)->stream_groups[index];
    return true;
}

bool ff_vive_fsp_group_info(uint64_t group, uint64_t *id, uint64_t *count)
{
    const AVStreamGroup *g = fsp_group(group);
    *id = g->id;
    *count = g->nb_streams;
    return true;
}

bool ff_vive_fsp_group_member(uint64_t group, uint64_t index, uint64_t *member)
{
    *member = fsp_group(group)->streams[index]->index;
    return true;
}

bool ff_vive_fsp_number_error(uint64_t error)
{
    if (error == 1)
        errno = ERANGE;
    else
        (void)strtol("", NULL, 0); /* The host libc defines errno when no digit was consumed. */
    return true;
}

bool ff_vive_fsp_dup(const uint8_t *key, size_t length, uint64_t *handle)
{
    *handle = (uintptr_t)av_strndup((const char *)key, length);
    return true;
}

bool ff_vive_fsp_tag(uint64_t stream, uint64_t key, uint64_t *value)
{
    const AVDictionaryEntry *tag = av_dict_get(fsp_st(stream)->metadata, (const char *)(uintptr_t)key, NULL, 0);
    *value = tag ? (uintptr_t)tag->value : 0;
    return true;
}

bool ff_vive_fsp_equals(uint64_t value, const uint8_t *text, size_t length, uint64_t *equal)
{
    const char *s = (const char *)(uintptr_t)value;
    *equal = strlen(s) == length && !memcmp(s, text, length);
    return true;
}

bool ff_vive_fsp_free(uint64_t key)
{
    av_free((void *)(uintptr_t)key);
    return true;
}

bool ff_vive_fsp_invalid(uint64_t ctx, const uint8_t *text, size_t length)
{
    av_log(fsp_ctx(ctx), AV_LOG_ERROR, "Invalid stream specifier: %s.\n", (const char *)text);
    return true;
}

int avformat_match_stream_specifier(AVFormatContext *s, AVStream *st, const char *spec)
{
    uint64_t ret;
    av_assert0(vive_format_specifier_match((uintptr_t)s, (uintptr_t)st,
                                          (const uint8_t *)spec, strlen(spec),
                                          LONG_MAX, AVERROR(EINVAL), AVERROR(ENOMEM), &ret));
    return (int)ret;
}
