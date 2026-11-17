/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

bool ff_vive_md_next(uint64_t field, uint64_t previous, uint64_t *entry, uint64_t *key)
{
    const AVDictionary *d = *(AVDictionary **)(uintptr_t)field;
    const AVDictionaryEntry *e = av_dict_iterate(d, (const AVDictionaryEntry *)(uintptr_t)previous);
    *entry = (uintptr_t)e;
    *key = e ? (uintptr_t)e->key : 0;
    return true;
}

bool ff_vive_md_row(uint64_t table, uint64_t index, uint64_t *native, uint64_t *generic)
{
    const AVMetadataConv *row = (const AVMetadataConv *)(uintptr_t)table + index;
    *native = (uintptr_t)row->native;
    *generic = (uintptr_t)row->generic;
    return true;
}

bool ff_vive_md_match(uint64_t left, uint64_t right, uint64_t *same)
{
    const char *a = (const char *)(uintptr_t)left, *b = (const char *)(uintptr_t)right;
    return vive_format_metadata_equal((const uint8_t *)a, strlen(a), (const uint8_t *)b, strlen(b), same);
}

bool ff_vive_md_append(uint64_t previous, uint64_t key, uint64_t entry, uint64_t *next)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)previous;
    const AVDictionaryEntry *e = (const AVDictionaryEntry *)(uintptr_t)entry;
    av_dict_set(&d, (const char *)(uintptr_t)key, e->value, AV_DICT_MULTIKEY | AV_DICT_DEDUP);
    *next = (uintptr_t)d;
    return true;
}

bool ff_vive_md_publish(uint64_t field, uint64_t builder)
{
    AVDictionary **d = (AVDictionary **)(uintptr_t)field;
    av_dict_free(d);
    *d = (AVDictionary *)(uintptr_t)builder;
    return true;
}

bool ff_vive_md_counts(uint64_t context, uint64_t *streams, uint64_t *chapters, uint64_t *programs)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)context;
    *streams = c->nb_streams;
    *chapters = c->nb_chapters;
    *programs = c->nb_programs;
    return true;
}

bool ff_vive_md_field(uint64_t context, uint64_t kind, uint64_t i, uint64_t *field)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)context;
    switch (kind) {
    case 0: *field = (uintptr_t)&c->metadata; break;
    case 1: *field = (uintptr_t)&c->streams[i]->metadata; break;
    case 2: *field = (uintptr_t)&c->chapters[i]->metadata; break;
    case 3: *field = (uintptr_t)&c->programs[i]->metadata; break;
    }
    return true;
}

void ff_metadata_conv(AVDictionary **m, const AVMetadataConv *dest, const AVMetadataConv *src)
{
    vive_format_metadata_convert((uintptr_t)m, (uintptr_t)dest, (uintptr_t)src);
}

void ff_metadata_conv_ctx(AVFormatContext *c, const AVMetadataConv *dest, const AVMetadataConv *src)
{
    vive_format_metadata_context((uintptr_t)c, (uintptr_t)dest, (uintptr_t)src);
}
