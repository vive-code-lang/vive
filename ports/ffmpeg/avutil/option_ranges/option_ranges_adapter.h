/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_ranges.h"
#include "libavutil/intfloat.h"

bool ff_vive_ranges_allocate(uint64_t *header, uint64_t *table, uint64_t *item)
{
    *header = (uintptr_t)av_mallocz(sizeof(AVOptionRanges));
    *table  = (uintptr_t)av_mallocz(sizeof(AVOptionRange *));
    *item   = (uintptr_t)av_mallocz(sizeof(AVOptionRange));
    return true;
}
bool ff_vive_ranges_lookup(uint64_t object, uint64_t key, uint64_t flags, uint64_t *field,
                           uint64_t *kind, uint64_t *low, uint64_t *high)
{
    const AVOption *o = av_opt_find((void *)(uintptr_t)object, (const char *)(uintptr_t)key,
                                    NULL, 0, (int)flags);
    *field = (uintptr_t)o;
    *kind = o ? o->type : 0;
    *low  = o ? av_double2int(o->min) : 0;
    *high = o ? av_double2int(o->max) : 0;
    return true;
}
bool ff_vive_ranges_set_pointer(uint64_t address, uint64_t value)
{
    *(AVOptionRanges **)(uintptr_t)address = (AVOptionRanges *)(uintptr_t)value;
    return true;
}
bool ff_vive_ranges_release(uint64_t pointer)
{
    av_free((void *)(uintptr_t)pointer);
    return true;
}
bool ff_vive_ranges_fill(uint64_t header, uint64_t table, uint64_t item, uint64_t low,
                         uint64_t high, uint64_t component_low, uint64_t component_high)
{
    AVOptionRanges *ranges = (AVOptionRanges *)(uintptr_t)header;
    AVOptionRange *range = (AVOptionRange *)(uintptr_t)item;
    ranges->range = (AVOptionRange **)(uintptr_t)table;
    ranges->range[0] = range;
    ranges->nb_ranges = ranges->nb_components = range->is_range = 1;
    range->value_min = av_int2double(low);
    range->value_max = av_int2double(high);
    range->component_min = av_int2double(component_low);
    range->component_max = av_int2double(component_high);
    return true;
}
bool ff_vive_ranges_callback(uint64_t output, uint64_t object, uint64_t key, uint64_t flags,
                             uint64_t *present, uint64_t *status)
{
    const AVClass *cls = *(const AVClass **)(uintptr_t)object;
    *present = !!cls->query_ranges;
    *status = cls->query_ranges ? (uint64_t)(int64_t)cls->query_ranges(
        (AVOptionRanges **)(uintptr_t)output, (void *)(uintptr_t)object,
        (const char *)(uintptr_t)key, (int)flags) : 0;
    return true;
}
bool ff_vive_ranges_default(uint64_t output, uint64_t object, uint64_t key, uint64_t flags, uint64_t *status)
{
    *status = (uint64_t)(int64_t)av_opt_query_ranges_default((AVOptionRanges **)(uintptr_t)output,
        (void *)(uintptr_t)object, (const char *)(uintptr_t)key, (int)flags);
    return true;
}
bool ff_vive_ranges_set_components(uint64_t output, uint64_t count)
{
    (*(AVOptionRanges **)(uintptr_t)output)->nb_components = (int)count;
    return true;
}
bool ff_vive_ranges_inspect(uint64_t output, uint64_t *header, uint64_t *table,
                            uint64_t *ranges, uint64_t *components)
{
    AVOptionRanges *r = *(AVOptionRanges **)(uintptr_t)output;
    *header = (uintptr_t)r;
    *table = r ? (uintptr_t)&r->range : 0;
    *ranges = r ? (uint32_t)r->nb_ranges : 0;
    *components = r ? (uint32_t)r->nb_components : 0;
    return true;
}
bool ff_vive_ranges_slot(uint64_t header, uint64_t index, uint64_t *cell, uint64_t *item, uint64_t *string_field)
{
    AVOptionRange **p = &((AVOptionRanges *)(uintptr_t)header)->range[index];
    *cell = (uintptr_t)p;
    *item = (uintptr_t)*p;
    *string_field = *p ? (uintptr_t)&(*p)->str : 0;
    return true;
}
bool ff_vive_ranges_release_pointer(uint64_t address)
{
    av_freep((void *)(uintptr_t)address);
    return true;
}
