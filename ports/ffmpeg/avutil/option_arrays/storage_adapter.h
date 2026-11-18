/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_arrays.h"
#define ARR_PTR(value) ((void *)(uintptr_t)(value))

bool ff_vive_arr_pointer(uint64_t field, uint64_t *value)
{
    void *data;
    memcpy(&data, ARR_PTR(field), sizeof(data));
    *value = (uintptr_t)data;
    return true;
}

bool ff_vive_arr_put_pointer(uint64_t field, uint64_t value)
{
    void *data = ARR_PTR(value);
    memcpy(ARR_PTR(field), &data, sizeof(data));
    return true;
}

bool ff_vive_arr_field(uint64_t field, uint64_t *data, uint64_t *count)
{
    ff_vive_arr_pointer(field, data);
    *count = *opt_array_pcount(ARR_PTR(field));
    return true;
}

bool ff_vive_arr_put_array(uint64_t field, uint64_t data, uint64_t count)
{
    ff_vive_arr_put_pointer(field, data);
    *opt_array_pcount(ARR_PTR(field)) = count;
    return true;
}

bool ff_vive_arr_binary(uint64_t field, uint64_t *data, uint64_t *size)
{
    ff_vive_arr_pointer(field, data);
    *size = *(int *)((uint8_t *)ARR_PTR(field) + sizeof(void *));
    return true;
}

bool ff_vive_arr_put_binary(uint64_t field, uint64_t data, uint64_t size)
{
    ff_vive_arr_put_pointer(field, data);
    *(int *)((uint8_t *)ARR_PTR(field) + sizeof(void *)) = size;
    return true;
}

bool ff_vive_arr_stride(uint64_t type, uint64_t *size)
{
    *size = opt_type_desc[type].size;
    return true;
}

bool ff_vive_arr_limits(uint64_t option, uint64_t *low, uint64_t *high, uint64_t *sep)
{
    const AVOption *o = ARR_PTR(option);
    const AVOptionArrayDef *a = o->default_val.arr;
    *low = a ? a->size_min : 0;
    *high = a ? a->size_max : 0;
    *sep = opt_array_sep(o);
    return true;
}

bool ff_vive_arr_properties(uint64_t option, uint64_t *kind, uint64_t *offset)
{
    const AVOption *o = ARR_PTR(option);
    *kind = o->type;
    *offset = (int64_t)o->offset;
    return true;
}

bool ff_vive_arr_next(uint64_t object, uint64_t previous, uint64_t *option)
{
    *option = (uintptr_t)av_opt_next(ARR_PTR(object), ARR_PTR(previous));
    return true;
}

bool ff_vive_arr_allocate(uint64_t count, uint64_t size, uint64_t *data)
{
    *data = (uintptr_t)av_calloc(count, size);
    return true;
}

bool ff_vive_arr_resize(uint64_t data, uint64_t count, uint64_t size, uint64_t *grown)
{
    *grown = (uintptr_t)av_realloc_array(ARR_PTR(data), count, size);
    return true;
}

bool ff_vive_arr_release(uint64_t data)
{
    av_free(ARR_PTR(data));
    return true;
}

bool ff_vive_arr_move(uint64_t dst, uint64_t src, uint64_t size)
{
    if (size) memmove(ARR_PTR(dst), ARR_PTR(src), size);
    return true;
}

bool ff_vive_arr_zero(uint64_t dst, uint64_t size)
{
    memset(ARR_PTR(dst), 0, size);
    return true;
}

bool ff_vive_arr_strdup(uint64_t text, uint64_t *data)
{
    *data = (uintptr_t)av_strdup(ARR_PTR(text));
    return true;
}

bool ff_vive_arr_memdup(uint64_t data, uint64_t size, uint64_t *copy)
{
    *copy = (uintptr_t)av_memdup(ARR_PTR(data), size);
    return true;
}

bool ff_vive_arr_dict_free(uint64_t dst)
{
    av_dict_free(ARR_PTR(dst));
    return true;
}

bool ff_vive_arr_dict_copy(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_dict_copy(ARR_PTR(dst), ARR_PTR(src), 0);
    return true;
}

bool ff_vive_arr_layout_free(uint64_t field)
{
    av_channel_layout_uninit(ARR_PTR(field));
    return true;
}

bool ff_vive_arr_layout_map(uint64_t field, uint64_t *map)
{
    const AVChannelLayout *layout = ARR_PTR(field);
    *map = layout->order == AV_CHANNEL_ORDER_CUSTOM ? (uintptr_t)layout->u.map : 0;
    return true;
}

bool ff_vive_arr_layout_copy(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_channel_layout_copy(ARR_PTR(dst), ARR_PTR(src));
    return true;
}

bool ff_vive_arr_unhandled(uint64_t object, uint64_t kind)
{
    av_log(ARR_PTR(object), AV_LOG_ERROR, "Unhandled option type: %d\n", (int)kind);
    return true;
}

bool ff_vive_arr_lookup(uint64_t object, uint64_t name, uint64_t flags,
                        uint64_t *option, uint64_t *target)
{
    void *owner = NULL;
    *option = (uintptr_t)av_opt_find2(ARR_PTR(object), ARR_PTR(name), NULL, 0, flags, &owner);
    *target = (uintptr_t)owner;
    return true;
}
bool ff_vive_arr_prepare(uint64_t object, uint64_t name, uint64_t flags, uint64_t *code,
                         uint64_t *option, uint64_t *target, uint64_t *field)
{
    const AVOption *o = NULL;
    void *owner = NULL, *dst = NULL;
    *code = (int64_t)opt_set_init(ARR_PTR(object), ARR_PTR(name), flags, 0, &owner, &o, &dst);
    *option = (uintptr_t)o;
    *target = (uintptr_t)owner;
    *field = (uintptr_t)dst;
    return true;
}
