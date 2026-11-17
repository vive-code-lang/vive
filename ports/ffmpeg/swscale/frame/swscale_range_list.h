/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_frame.h>

bool ff_vive_sws_range_entry(uint64_t h, uint64_t i, uint64_t *start, uint64_t *length)
{
    const Range *p = &((RangeList *)(uintptr_t)h)->ranges[i];
    *start = p->start;
    *length = p->len;
    return true;
}

bool ff_vive_sws_ranges_reserve(uint64_t h, uint64_t n, uint64_t *ok)
{
    RangeList *list = (RangeList *)(uintptr_t)h;
    Range *tmp = av_fast_realloc(list->ranges, &list->ranges_allocated, n * sizeof(*tmp));
    *ok = tmp != NULL;
    if (tmp) list->ranges = tmp;
    return true;
}

bool ff_vive_sws_range_replace(uint64_t h, uint64_t target, uint64_t past, uint64_t tail,
                               uint64_t start, uint64_t len, uint64_t count)
{
    RangeList *list = (RangeList *)(uintptr_t)h;
    if (past != target + 1 && tail)
        memmove(list->ranges + target + 1, list->ranges + past, tail * sizeof(*list->ranges));
    list->ranges[target] = (Range){ .start = start, .len = len };
    list->nb_ranges = count;
    return true;
}
