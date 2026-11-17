/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CBS_SYNTAX_MEMBER_H
#define VIVE_H26X_CBS_SYNTAX_MEMBER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Native object projection for a named CBS syntax element. The trace
 * spelling may differ from the field name, especially for subscripts. */
typedef struct FFViveCBSMember {
    const char *label;
    size_t offset, size, stride[5];
    bool sign;
} FFViveCBSMember;

#define FFV_CBS_MEMBER_AT(t, f) (((t *)0)->f)
#define FFV_CBS_MEMBER_DESC(t, f, l, e, ...) \
    { (l), offsetof(t, f), sizeof(e), { __VA_ARGS__ }, \
      _Generic((e), int8_t: true, int16_t: true, int32_t: true, int64_t: true, default: false) }
#define FFV_CBS_MEMBER0(t, f, l) FFV_CBS_MEMBER_DESC(t, f, l, FFV_CBS_MEMBER_AT(t, f), 0)
#define FFV_CBS_MEMBER1(t, f, l) FFV_CBS_MEMBER_DESC(t, f, l, FFV_CBS_MEMBER_AT(t, f)[0], \
    sizeof(FFV_CBS_MEMBER_AT(t, f)[0]))

#define FFV_CBS_MEMBER2(t, f, l) FFV_CBS_MEMBER_DESC(t, f, l, FFV_CBS_MEMBER_AT(t, f)[0][0], \
    sizeof(FFV_CBS_MEMBER_AT(t, f)[0]), sizeof(FFV_CBS_MEMBER_AT(t, f)[0][0]))

static inline uint64_t ffv_cbs_member_load(const void *p, const FFViveCBSMember *field)
{
    switch (field->size) {
    case 1: { uint8_t v; memcpy(&v, p, 1); return field->sign ? (uint64_t)(int8_t)v : v; }
    case 2: { uint16_t v; memcpy(&v, p, 2); return field->sign ? (uint64_t)(int16_t)v : v; }
    case 4: { uint32_t v; memcpy(&v, p, 4); return field->sign ? (uint64_t)(int32_t)v : v; }
    default: { uint64_t v; memcpy(&v, p, 8); return v; }
    }
}

static inline void ffv_cbs_member_store(void *p, const FFViveCBSMember *field, uint64_t value)
{
    switch (field->size) {
    case 1: { uint8_t v = value; memcpy(p, &v, 1); break; }
    case 2: { uint16_t v = value; memcpy(p, &v, 2); break; }
    case 4: { uint32_t v = value; memcpy(p, &v, 4); break; }
    default: memcpy(p, &value, 8); break;
    }
}
#endif
