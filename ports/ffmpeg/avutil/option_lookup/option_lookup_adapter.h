/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_lookup.h"

bool ff_vive_opt_class(uint64_t object, uint64_t *result)
{
    *result = (uintptr_t)*(const AVClass *const *)(uintptr_t)object;
    return true;
}

bool ff_vive_opt_first(uint64_t cls, uint64_t *result)
{
    *result = (uintptr_t)((const AVClass *)(uintptr_t)cls)->option;
    return true;
}

bool ff_vive_opt_name(uint64_t item, uint64_t *name)
{
    *name = (uintptr_t)((const AVOption *)(uintptr_t)item)->name;
    return true;
}

bool ff_vive_opt_fields(uint64_t item, uint64_t *unit, uint64_t *flags, uint64_t *constant,
                        uint64_t *array, uint64_t *offset)
{
    const AVOption *o = (const AVOption *)(uintptr_t)item;
    *unit = (uintptr_t)o->unit;
    *flags = (unsigned)o->flags;
    *constant = o->type == AV_OPT_TYPE_CONST;
    *array = !!(o->type & AV_OPT_TYPE_FLAG_ARRAY);
    *offset = (uint64_t)(int64_t)o->offset;
    return true;
}

typedef struct FFViveOptionQuery {
    const char *text[2];
    size_t length[2];
    unsigned measured;
} FFViveOptionQuery;

bool ff_vive_opt_equal_cstr(uint64_t candidate, uint64_t handle, uint64_t field, uint64_t *yes)
{
    FFViveOptionQuery *query = (void *)(uintptr_t)handle;
    const char *text = query->text[field];
    unsigned bit = 1U << field;
    if (!(query->measured & bit)) {
        query->length[field] = strlen(text);
        query->measured |= bit;
    }
    size_t n = query->length[field];
    const char *s = (const char *)(uintptr_t)candidate;
    return vive_ff_opt_equal((const uint8_t *)s, av_strnlen(s, n + 1),
                             (const uint8_t *)text, n, yes);
}

bool ff_vive_opt_child(uint64_t object, uint64_t previous, uint64_t *child)
{
    *child = (uintptr_t)av_opt_child_next((void *)(uintptr_t)object, (void *)(uintptr_t)previous);
    return true;
}

bool ff_vive_opt_child_class(uint64_t cls, uint64_t token, uint64_t *child, uint64_t *next)
{
    void *cursor = (void *)(uintptr_t)token;
    *child = (uintptr_t)av_opt_child_class_iterate((const AVClass *)(uintptr_t)cls, &cursor);
    *next = (uintptr_t)cursor;
    return true;
}

bool ff_vive_opt_lookup(uint64_t object, uint64_t name, uint64_t unit, uint64_t search,
                        uint64_t *found, uint64_t *target)
{
    void *owner = NULL;
    *found = (uintptr_t)av_opt_find2((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                     (const char *)(uintptr_t)unit, 0, (int)search, &owner);
    *target = (uintptr_t)owner;
    return true;
}

bool ff_vive_opt_read_int(uint64_t object, uint64_t name, uint64_t *value)
{
    int64_t number;
    if (av_opt_get_int((void *)(uintptr_t)object, (const char *)(uintptr_t)name, 0, &number) < 0)
        return false;
    *value = (uint64_t)number;
    return true;
}

bool ff_vive_opt_mask(uint64_t item, uint64_t *value)
{
    *value = (uint64_t)((const AVOption *)(uintptr_t)item)->default_val.i64;
    return true;
}

bool ff_vive_opt_default(uint64_t object, uint64_t descriptor, uint64_t *status)
{
    *status = (uint64_t)(int64_t)av_opt_is_set_to_default((void *)(uintptr_t)object,
                                                          (const AVOption *)(uintptr_t)descriptor);
    return true;
}
