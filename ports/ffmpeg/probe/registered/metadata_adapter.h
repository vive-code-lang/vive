/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <output_adapter.h>
bool ff_vive_probe_open_section(uint64_t out, uint64_t section, uint64_t data)
{ avtext_print_section_header(ff_vive_field_context(out), (const void *)(uintptr_t)data, section); return true; }

bool ff_vive_probe_close_section(uint64_t out)
{ avtext_print_section_footer(ff_vive_field_context(out)); return true; }

bool ff_vive_probe_tag_next(uint64_t dictionary, uint64_t previous, uint64_t *next, uint64_t *key, uint64_t *value)
{
    const AVDictionaryEntry *entry = av_dict_iterate((const AVDictionary *)(uintptr_t)dictionary,
                                                     (const AVDictionaryEntry *)(uintptr_t)previous);
    *next=(uintptr_t)entry;
    *key=entry ? (uintptr_t)entry->key : 0;
    *value=entry ? (uintptr_t)entry->value : 0;
    return true;
}

bool ff_vive_probe_tag(uint64_t out, uint64_t key, uint64_t value, uint64_t *status)
{
    *status=(int64_t)avtext_print_string(ff_vive_field_context(out), (const char *)(uintptr_t)key,
                                         (const char *)(uintptr_t)value, AV_TEXTFORMAT_PRINT_STRING_VALIDATE);
    return true;
}
bool ff_vive_probe_validated(uint64_t out, const uint8_t *key, size_t n, uint64_t value)
{
    avtext_print_string(ff_vive_field_context(out),(const char *)key,(const char *)(uintptr_t)value,
                        AV_TEXTFORMAT_PRINT_STRING_VALIDATE);
    return true;
}

bool ff_vive_probe_format_identity(uint64_t context, uint64_t *url, uint64_t *name, uint64_t *detail,
                                   uint64_t *streams, uint64_t *programs, uint64_t *groups, uint64_t *score)
{
    const AVFormatContext *f=(const AVFormatContext *)(uintptr_t)context;
    *url=(uintptr_t)f->url; *name=(uintptr_t)f->iformat->name; *detail=(uintptr_t)f->iformat->long_name;
    *streams=f->nb_streams; *programs=f->nb_programs; *groups=f->nb_stream_groups; *score=f->probe_score;
    return true;
}
bool ff_vive_probe_format_clock(uint64_t context, uint64_t *start, uint64_t *duration, uint64_t *rate, uint64_t *pb, uint64_t *tags)
{
    const AVFormatContext *f=(const AVFormatContext *)(uintptr_t)context;
    *start=f->start_time; *duration=f->duration; *rate=f->bit_rate; *pb=(uintptr_t)f->pb; *tags=(uintptr_t)f->metadata;
    return true;
}
bool ff_vive_probe_size(uint64_t pb, uint64_t *size)
{ *size=avio_size((AVIOContext *)(uintptr_t)pb); return true; }

bool ff_vive_probe_chapter(uint64_t context, uint64_t index, uint64_t *id, uint64_t *num, uint64_t *den,
                           uint64_t *start, uint64_t *end, uint64_t *tags)
{
    const AVChapter *c=((const AVFormatContext *)(uintptr_t)context)->chapters[index];
    *id=c->id; *num=(int64_t)c->time_base.num; *den=(int64_t)c->time_base.den;
    *start=c->start; *end=c->end; *tags=(uintptr_t)c->metadata;
    return true;
}
