/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_dict.h>

bool vive_dict_fields(uint64_t dictionary, uint64_t *base, uint64_t *count)
{
    const AVDictionary *m = (const void *)(uintptr_t)dictionary;
    *base = (uintptr_t)m->elems;
    *count = m->count;
    return true;
}

static size_t vive_dict_extent(const char *text, size_t limit)
{
    if (limit <= sizeof(uint64_t))
        return av_strnlen(text, limit);
    const char *end = memchr(text, 0, limit);
    return end ? (size_t)(end - text) : limit;
}

bool vive_dict_candidate(uint64_t dictionary, uint64_t index, uint64_t *key)
{
    const AVDictionary *m = (const void *)(uintptr_t)dictionary;
    *key = (uintptr_t)m->elems[index].key;
    return true;
}

bool vive_dict_spelling_step(uint64_t left, uint64_t right, uint64_t *letters,
                             uint64_t *next_left, uint64_t *next_right)
{
    uint8_t a = *(const uint8_t *)(uintptr_t)left, b = *(const uint8_t *)(uintptr_t)right;
    *letters = a | (unsigned)b << 8;
    *next_left = left + !!a;
    *next_right = right + !!b;
    return true;
}

bool vive_dict_dup(uint64_t source, uint64_t *ptr)
{
    char *text = av_strdup((const char *)(uintptr_t)source);
    *ptr = (uintptr_t)text;
    return text != NULL;
}

bool vive_dict_release(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool vive_dict_table(uint64_t owner, uint64_t *dictionary)
{
    *dictionary = (uintptr_t)*(AVDictionary **)(uintptr_t)owner;
    return true;
}

bool vive_dict_create(uint64_t owner, uint64_t *dictionary)
{
    AVDictionary **pm = (void *)(uintptr_t)owner;
    *pm = av_mallocz(sizeof(**pm));
    *dictionary = (uintptr_t)*pm;
    return *pm != NULL;
}

bool vive_dict_dispose(uint64_t owner, uint64_t dictionary)
{
    AVDictionary *m = (void *)(uintptr_t)dictionary;
    av_freep(&m->elems);
    av_freep((void *)(uintptr_t)owner);
    return true;
}

bool vive_dict_reserve(uint64_t dictionary, uint64_t count)
{
    AVDictionary *m = (void *)(uintptr_t)dictionary;
    AVDictionaryEntry *entries = av_realloc_array(m->elems, count, sizeof(*entries));
    if (!entries)
        return false;
    m->elems = entries;
    return true;
}

bool vive_dict_detach(uint64_t dictionary, uint64_t entry, uint64_t last, uint64_t *key, uint64_t *value)
{
    AVDictionary *m = (void *)(uintptr_t)dictionary;
    AVDictionaryEntry *e = (void *)(uintptr_t)entry;
    *key = (uintptr_t)e->key;
    *value = (uintptr_t)e->value;
    *e = m->elems[last];
    m->count = last;
    return true;
}

bool vive_dict_install(uint64_t dictionary, uint64_t index, uint64_t count, uint64_t key, uint64_t value)
{
    AVDictionary *m = (void *)(uintptr_t)dictionary;
    m->elems[index] = (AVDictionaryEntry){ (char *)(uintptr_t)key, (char *)(uintptr_t)value };
    m->count = count;
    return true;
}

bool vive_dict_value(uint64_t entry, uint64_t *ptr)
{
    const AVDictionaryEntry *e = (const void *)(uintptr_t)entry;
    *ptr = (uintptr_t)e->value;
    return true;
}

bool vive_dict_equal(uint64_t a, uint64_t b, uint64_t *same)
{
    const char *left = (const void *)(uintptr_t)a, *right = (const void *)(uintptr_t)b;
    size_t n = strlen(right);
    return vive_dict_key((const uint8_t *)left, vive_dict_extent(left, n + 1),
                         (const uint8_t *)right, n, AV_DICT_MATCH_CASE, same);
}

bool vive_dict_len(uint64_t text, uint64_t *size)
{
    *size = strlen((const char *)(uintptr_t)text);
    return true;
}

bool vive_dict_resize_value(uint64_t entry, uint64_t size)
{
    AVDictionaryEntry *e = (void *)(uintptr_t)entry;
    char *next = av_realloc(e->value, size);
    if (!next)
        return false;
    e->value = next;
    return true;
}

bool vive_dict_suffix(uint64_t entry, uint64_t at, uint64_t source, uint64_t size)
{
    AVDictionaryEntry *e = (void *)(uintptr_t)entry;
    uint64_t written;
    return vive_dict_copy_bytes((const uint8_t *)(uintptr_t)source, size,
                                (uint8_t *)e->value + at, size, &written);
}

bool vive_dict_copy_one(uint64_t owner, uint64_t source, uint64_t index, uint64_t flags, uint64_t *result)
{
    const AVDictionary *src = (const void *)(uintptr_t)source;
    const AVDictionaryEntry *e = &src->elems[index];
    *result = (uint32_t)av_dict_set((AVDictionary **)(uintptr_t)owner, e->key, e->value, flags);
    return true;
}

int av_dict_count(const AVDictionary *m)
{
    uint64_t count;
    av_assert0(vive_dict_count((uintptr_t)m, &count));
    return count;
}

const AVDictionaryEntry *av_dict_iterate(const AVDictionary *m,
                                         const AVDictionaryEntry *prev)
{
    uint64_t entry;
    av_assert0(vive_dict_iter((uintptr_t)m, (uintptr_t)prev, sizeof(*prev), &entry));
    return (const AVDictionaryEntry *)(uintptr_t)entry;
}

AVDictionaryEntry *av_dict_get(const AVDictionary *m, const char *key,
                               const AVDictionaryEntry *prev, int flags)
{
    uint64_t entry;
    av_assert0(vive_dict_find((uintptr_t)m, (uintptr_t)key, (uintptr_t)prev,
                              sizeof(*prev), (uint32_t)flags, &entry));
    return (AVDictionaryEntry *)(uintptr_t)entry;
}

int av_dict_set(AVDictionary **pm, const char *key, const char *value,
                int flags)
{
    uint64_t status;
    av_assert0(vive_dict_set((uintptr_t)pm, (uintptr_t)*pm, (uintptr_t)key,
                             (uintptr_t)value, (uint32_t)flags, sizeof(AVDictionaryEntry), &status));
    return (int32_t)status;
}

int av_dict_set_int(AVDictionary **pm, const char *key, int64_t value,
                int flags)
{
    uint8_t text[22];
    uint64_t adapted;
    av_assert0(vive_dict_integer(text, sizeof(text), (uint64_t)value, (uint32_t)flags, &adapted));
    return av_dict_set(pm, key, (const char *)text, (int32_t)adapted);
}

void av_dict_free(AVDictionary **pm)
{
    uint64_t cleared;
    av_assert0(vive_dict_clear((uintptr_t)pm, sizeof(AVDictionaryEntry), &cleared));
}

int av_dict_copy(AVDictionary **dst, const AVDictionary *src, int flags)
{
    uint64_t status;
    av_assert0(vive_dict_copy((uintptr_t)dst, (uintptr_t)src, (uint32_t)flags, &status));
    return (int32_t)status;
}

#define VIVE_DICT_TEXT_ADAPTER
#include <dict_text.h>
