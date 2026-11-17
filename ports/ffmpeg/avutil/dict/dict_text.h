/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DICT_TEXT_H
#define VIVE_DICT_TEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dict_text_parse(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dict_text_print(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dt_input(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dt_storage(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dt_bound(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dt_region(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dt_stored(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dt_strlen(uint64_t, uint64_t *);
bool ff_vive_dt_allocate(uint64_t, uint64_t *);
bool ff_vive_dt_capture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dt_token(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dt_set(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dt_free(uint64_t);
bool ff_vive_dt_empty(uint64_t, uint64_t *);
bool ff_vive_dt_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dt_writer(uint64_t, uint64_t, uint64_t);
bool ff_vive_dt_byte(uint64_t, uint64_t);
bool ff_vive_dt_text(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dt_finish(uint64_t, uint64_t *);
#endif

#ifdef VIVE_DICT_TEXT_ADAPTER
typedef struct FFDictParseText {
    AVDictionary **slot;
    const char *input[3];
    size_t length[3];
    char local[256];
} FFDictParseText;

typedef struct FFDictPrintText {
    const AVDictionary *dict;
    char **out;
    char special[3];
    AVBPrint buffer;
} FFDictPrintText;

bool ff_vive_dt_input(uint64_t job, uint64_t i, uint64_t *n)
{
    const char *s = ((FFDictParseText *)(uintptr_t)job)->input[i];
    *n = s ? strlen(s) : 0;
    return true;
}

bool ff_vive_dt_storage(uint64_t job, uint64_t *existing, uint64_t *local, uint64_t *size)
{
    FFDictParseText *p = (FFDictParseText *)(uintptr_t)job;
    *existing = av_dict_count(*p->slot);
    if (*existing) {
        for (int i = 0; i < 3; i++)
            p->length[i] = p->input[i] ? strlen(p->input[i]) : 0;
    }
    *local = (uintptr_t)p->local;
    *size = sizeof(p->local);
    return true;
}

bool ff_vive_dt_bound(uint64_t job, uint64_t i, uint64_t *address, uint64_t *n)
{
    const FFDictParseText *p = (const FFDictParseText *)(uintptr_t)job;
    *address = (uintptr_t)p->input[i];
    *n = p->length[i];
    return true;
}

bool ff_vive_dt_region(uint64_t job, uint64_t i, uint64_t *address, uint64_t *width)
{
    const FFDictParseText *p = (const FFDictParseText *)(uintptr_t)job;
    const AVDictionary *m = *p->slot;
    if (i == 0) {
        *address = (uintptr_t)p->slot;
        *width = sizeof(*p->slot);
    } else if (i == 1) {
        *address = (uintptr_t)m;
        *width = sizeof(*m);
    } else {
        *address = (uintptr_t)m->elems;
        *width = m->count * sizeof(*m->elems);
    }
    return true;
}

bool ff_vive_dt_stored(uint64_t job, uint64_t i, uint64_t *key, uint64_t *value)
{
    const FFDictParseText *p = (const FFDictParseText *)(uintptr_t)job;
    const AVDictionaryEntry *e = &(*p->slot)->elems[i];
    *key = (uintptr_t)e->key;
    *value = (uintptr_t)e->value;
    return true;
}

bool ff_vive_dt_strlen(uint64_t text, uint64_t *length)
{
    *length = strlen((const char *)(uintptr_t)text);
    return true;
}

bool ff_vive_dt_allocate(uint64_t size, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_malloc(size);
    return true;
}

bool ff_vive_dt_capture(uint64_t job, uint64_t i, uint64_t raw, uint64_t off, uint64_t n)
{
    FFDictParseText *p = (FFDictParseText *)(uintptr_t)job;
    char *dst = (char *)(uintptr_t)raw + off;
    if (n)
        memcpy(dst, p->input[i], n);
    dst[n] = 0;
    p->input[i] = dst;
    return true;
}

bool ff_vive_dt_token(uint64_t job, uint64_t at, uint64_t which, uint64_t *raw,
                      uint64_t *after, uint64_t *present)
{
    FFDictParseText *p = (FFDictParseText *)(uintptr_t)job;
    const char *cursor = p->input[0] + at;
    char *s = av_get_token(&cursor, p->input[which + 1]);
    *raw = (uintptr_t)s;
    *after = cursor - p->input[0];
    *present = s && *s;
    return true;
}

bool ff_vive_dt_set(uint64_t job, uint64_t key, uint64_t value, uint64_t flags, uint64_t *status)
{
    FFDictParseText *p = (FFDictParseText *)(uintptr_t)job;
    *status = (uint32_t)av_dict_set(p->slot, (char *)(uintptr_t)key,
                                    (char *)(uintptr_t)value, flags);
    return true;
}

bool ff_vive_dt_free(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool ff_vive_dt_empty(uint64_t job, uint64_t *ptr)
{
    FFDictPrintText *p = (FFDictPrintText *)(uintptr_t)job;
    *p->out = av_strdup("");
    *ptr = (uintptr_t)*p->out;
    return true;
}

bool ff_vive_dt_entry(uint64_t job, uint64_t previous, uint64_t *entry, uint64_t *key, uint64_t *value)
{
    FFDictPrintText *p = (FFDictPrintText *)(uintptr_t)job;
    const AVDictionaryEntry *e = av_dict_iterate(p->dict, (void *)(uintptr_t)previous);
    *entry = (uintptr_t)e;
    *key = e ? (uintptr_t)e->key : 0;
    *value = e ? (uintptr_t)e->value : 0;
    return true;
}

bool ff_vive_dt_writer(uint64_t job, uint64_t initial, uint64_t maximum)
{
    av_bprint_init(&((FFDictPrintText *)(uintptr_t)job)->buffer, initial, maximum);
    return true;
}

bool ff_vive_dt_byte(uint64_t job, uint64_t value)
{
    char c = value;
    av_bprint_append_data(&((FFDictPrintText *)(uintptr_t)job)->buffer, &c, 1);
    return true;
}

bool ff_vive_dt_text(uint64_t job, uint64_t string, uint64_t mode, uint64_t flags)
{
    FFDictPrintText *p = (FFDictPrintText *)(uintptr_t)job;
    av_bprint_escape(&p->buffer, (const char *)(uintptr_t)string, p->special, mode, flags);
    return true;
}

bool ff_vive_dt_finish(uint64_t job, uint64_t *status)
{
    FFDictPrintText *p = (FFDictPrintText *)(uintptr_t)job;
    *status = (uint32_t)av_bprint_finalize(&p->buffer, p->out);
    return true;
}

int av_dict_parse_string(AVDictionary **dict, const char *src, const char *keys,
                         const char *pairs, int flags)
{
    FFDictParseText p = { .slot = dict, .input = { src, keys, pairs } };
    uint64_t status;
    vive_dict_text_parse((uintptr_t)&p, (unsigned)flags, (uint32_t)AVERROR(EINVAL),
                         (uint32_t)AVERROR(ENOMEM), &status);
    return (int32_t)status;
}

int av_dict_get_string(const AVDictionary *dict, char **out, char key, char pair)
{
    FFDictPrintText p = { .dict = dict, .out = out, .special = { pair, key, 0 } };
    uint64_t status;
    vive_dict_text_print((uintptr_t)&p, (unsigned char)key, (unsigned char)pair, out != NULL,
                         (uint32_t)AVERROR(EINVAL), (uint32_t)AVERROR(ENOMEM), &status);
    return (int32_t)status;
}
#endif
