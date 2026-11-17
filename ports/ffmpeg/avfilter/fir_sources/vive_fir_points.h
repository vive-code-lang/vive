/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_POINTS_H
#define VIVE_FIR_POINTS_H
#include "libavutil/eval.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

typedef struct ViveFirPointList {
    const char *text;
    float **values;
    int *count, *capacity;
} ViveFirPointList;

static inline bool vfir_begin_list(ViveFirPointList *p, uint64_t *present)
{
    float *first = av_fast_realloc(NULL, p->capacity, sizeof(float));
    if (!first)
        return false;
    *p->values = first;
    *present = p->text != NULL;
    return true;
}

static inline bool vfir_read_number(ViveFirPointList *p, uint64_t offset,
                                    uint64_t *bits, uint64_t *end, uint64_t *more)
{
    char *tail;
    *bits = av_double2int(av_strtod(p->text + offset, &tail));
    *end = tail - p->text;
    *more = *tail && tail[1];
    return true;
}

static inline bool vfir_store_number(ViveFirPointList *p, uint64_t index, uint64_t bits)
{
    (*p->values)[index] = av_int2float(bits);
    *p->count = index + 1;
    return true;
}

static inline bool vfir_reserve_list(ViveFirPointList *p, uint64_t count)
{
    float *grown = av_fast_realloc(*p->values, p->capacity, count * sizeof(float));
    if (!grown)
        return false;
    *p->values = grown;
    return true;
}

#define VIVE_FIR_POINTS(tag, owner) \
bool tag##_begin_list(uint64_t h, uint64_t c, uint64_t *present) \
{ return vfir_begin_list(&owner(h)->points[c], present); } \
bool tag##_read_number(uint64_t h, uint64_t c, uint64_t pos, uint64_t *bits, uint64_t *end, uint64_t *more) \
{ return vfir_read_number(&owner(h)->points[c], pos, bits, end, more); } \
bool tag##_store_number(uint64_t h, uint64_t c, uint64_t i, uint64_t bits) \
{ return vfir_store_number(&owner(h)->points[c], i, bits); } \
bool tag##_reserve_list(uint64_t h, uint64_t c, uint64_t count) \
{ return vfir_reserve_list(&owner(h)->points[c], count); }
#endif
