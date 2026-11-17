/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_access.h"

bool ff_vive_access_lookup(uint64_t object, uint64_t name, uint64_t flags,
                           uint64_t *item, uint64_t *target)
{
    void *owner = NULL;
    *item = (uintptr_t)av_opt_find2((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                    NULL, 0, (int)flags, &owner);
    *target = (uintptr_t)owner;
    return true;
}
bool ff_vive_access_metadata(uint64_t item, uint64_t *kind, uint64_t *flags, uint64_t *offset)
{
    const AVOption *o = (const AVOption *)(uintptr_t)item;
    *kind = o->type;
    *flags = (unsigned)o->flags;
    *offset = (uint64_t)(int64_t)o->offset;
    return true;
}
bool ff_vive_access_state_offset(uint64_t object, uint64_t *offset)
{
    const AVClass *class = *(const AVClass *const *)(uintptr_t)object;
    *offset = (uint64_t)(int64_t)class->state_flags_offset;
    return true;
}
bool ff_vive_access_state_at(uint64_t address, uint64_t *flags)
{
    *flags = *(const unsigned *)(uintptr_t)address;
    return true;
}
bool ff_vive_access_report_type(uint64_t object, uint64_t descriptor, uint64_t expected)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR,
           "Tried to set option '%s' of type %s from value of type %s, "
           "this is not supported\n", o->name, opt_type_desc[TYPE_BASE(o->type)].name,
           opt_type_desc[expected].name);
    return true;
}
bool ff_vive_access_report_state(uint64_t object, uint64_t descriptor)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR, "Option '%s' is not a runtime option and "
           "so cannot be set after the object has been initialized\n", o->name);
    return true;
}
bool ff_vive_access_report_deprecated(uint64_t object, uint64_t descriptor, uint64_t name)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)object, AV_LOG_WARNING, "The \"%s\" option is deprecated: %s\n",
           (const char *)(uintptr_t)name, o->help);
    return true;
}

bool ff_vive_access_take_text(uint64_t field, uint64_t *old)
{
    uint8_t **dst = (uint8_t **)(uintptr_t)field;
    *old = (uintptr_t)*dst;
    *dst = NULL;
    return true;
}
bool ff_vive_access_put_text(uint64_t field, uint64_t value)
{
    *(uint8_t **)(uintptr_t)field = (uint8_t *)(uintptr_t)value;
    return true;
}
bool ff_vive_access_read_binary(uint64_t field, uint64_t *data, uint64_t *size)
{
    uint8_t **slot = (uint8_t **)(uintptr_t)field;
    *data = (uintptr_t)*slot;
    *size = (unsigned)*(int *)(slot + 1);
    return true;
}
bool ff_vive_access_put_binary(uint64_t field, uint64_t data, uint64_t size)
{
    uint8_t **slot = (uint8_t **)(uintptr_t)field;
    *slot = (uint8_t *)(uintptr_t)data;
    *(int *)(slot + 1) = (int)size;
    return true;
}
bool ff_vive_access_malloc(uint64_t size, uint64_t *out)
{
    *out = (uintptr_t)av_malloc(size);
    return true;
}
bool ff_vive_access_strdup(uint64_t source, uint64_t *out)
{
    *out = (uintptr_t)av_strdup((const char *)(uintptr_t)source);
    return true;
}
bool ff_vive_access_free(uint64_t value)
{
    av_free((void *)(uintptr_t)value);
    return true;
}
bool ff_vive_access_strlen(uint64_t value, uint64_t *size)
{
    *size = strlen((const char *)(uintptr_t)value);
    return true;
}
bool ff_vive_access_hex(uint64_t source, uint64_t len, uint64_t dst, uint64_t size)
{
    return vive_ff_opt_hex_view((const uint8_t *)(uintptr_t)source, len,
                                (uint8_t *)(uintptr_t)dst, size);
}
bool ff_vive_access_copy(uint64_t source, uint64_t dst, uint64_t size)
{
    return vive_ff_opt_copy_view((const uint8_t *)(uintptr_t)source, size,
                                 (uint8_t *)(uintptr_t)dst, size);
}
