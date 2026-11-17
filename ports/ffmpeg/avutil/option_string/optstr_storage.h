/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPTSTR_STORAGE_H
#define VIVE_OPTSTR_STORAGE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* libavutil/dict.c owns the private AVDictionary layout. */
size_t ff_vive_optstr_dict_extent(void);

static bool optstr_range_overlaps(const void *base, size_t size,
                                  const void *read, size_t n)
{
    uintptr_t a = (uintptr_t)base, b = (uintptr_t)read;
    return base && size && n && (a <= b ? b - a < size : a - b < n);
}

/* FFmpeg releases a nonnull allocation even when its logical size is zero.
 * A C-string terminator or an empty shorthand table can begin at that base. */
static bool optstr_allocation_overlaps(const void *base, size_t size,
                                       const void *read, size_t n)
{
    return optstr_range_overlaps(base, size ? size : 1, read, n);
}

static bool optstr_string_overlaps(const char *s, const void *read, size_t n)
{
    uintptr_t a = (uintptr_t)s, b = (uintptr_t)read;
    if (!s)
        return false;
    if (a >= b)
        return a - b < n;
    /* A read starting exactly at the terminating NUL still aliases. */
    return av_strnlen(s, b - a) == b - a;
}

static bool optstr_dictionary_overlaps(const AVDictionary *dict,
                                       const void *read, size_t n)
{
    if (!dict)
        return false;
    if (optstr_range_overlaps(dict, ff_vive_optstr_dict_extent(), read, n))
        return true;
    int count = av_dict_count(dict);
    if (count <= 0)
        return false;
    const AVDictionaryEntry *first = av_dict_iterate(dict, NULL);
    if (optstr_range_overlaps(first, count * sizeof(*first), read, n))
        return true;
    for (int i = 0; i < count; i++)
        if (optstr_string_overlaps(first[i].key, read, n) ||
            optstr_string_overlaps(first[i].value, read, n))
            return true;
    return false;
}

/* These are precisely the kinds of owned allocation handled by
 * opt_free_elem(). A channel's opaque user pointer remains caller-owned. */
static bool optstr_pointee_overlaps(enum AVOptionType type, const void *elem,
                                    const void *read, size_t n)
{
    switch (type) {
    case AV_OPT_TYPE_STRING:
        return optstr_string_overlaps(*(char *const *)elem, read, n);
    case AV_OPT_TYPE_BINARY: {
        uint8_t *const *data = elem;
        const int *length = (const int *)(data + 1);
        return optstr_allocation_overlaps(*data, (size_t)FFMAX(*length, 0), read, n);
    }
    case AV_OPT_TYPE_DICT:
        return optstr_dictionary_overlaps(*(AVDictionary *const *)elem, read, n);
    case AV_OPT_TYPE_CHLAYOUT: {
        const AVChannelLayout *layout = elem;
        return layout->order == AV_CHANNEL_ORDER_CUSTOM &&
               optstr_allocation_overlaps(layout->u.map,
                                         (size_t)FFMAX(layout->nb_channels, 0) * sizeof(*layout->u.map),
                                         read, n);
    }
    default:
        return false;
    }
}

/* Project just the field resolved by opt_set_init(). The scalar binary count
 * and array count are separate fields immediately following the pointer. */
static bool optstr_storage_overlaps(const AVOption *o, const void *field,
                                    const void *read, size_t n)
{
    enum AVOptionType type = TYPE_BASE(o->type);
    if (!read || !n || (unsigned)type >= FF_ARRAY_ELEMS(opt_type_desc))
        return false;
    size_t width = opt_type_desc[type].size;
    if (o->type & AV_OPT_TYPE_FLAG_ARRAY) {
        void *array = *(void *const *)field;
        unsigned count = *opt_array_pcount(field);
        if (optstr_range_overlaps(field, sizeof(array) + sizeof(count), read, n) ||
            optstr_allocation_overlaps(array, (size_t)count * width, read, n))
            return true;
        if (opt_is_pod(type))
            return false;
        for (unsigned i = 0; i < count; i++) {
            const void *elem = opt_array_pelem(o, array, i);
            if (optstr_pointee_overlaps(type, elem, read, n))
                return true;
        }
        return false;
    }
    if (type == AV_OPT_TYPE_BINARY) {
        uint8_t *const *data = field;
        const int *length = (const int *)(data + 1);
        return optstr_range_overlaps(field, sizeof(*data) + sizeof(*length), read, n) ||
               optstr_pointee_overlaps(type, field, read, n);
    }
    return optstr_range_overlaps(field, width, read, n) ||
           optstr_pointee_overlaps(type, field, read, n);
}
#endif
