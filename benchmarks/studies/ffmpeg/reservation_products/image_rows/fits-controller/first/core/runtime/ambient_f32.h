/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AMBIENT_F32_H
#define VIVE_AMBIENT_F32_H

#include "ieee.h"

/* The caller and these operations share the thread's floating environment. */
static inline bool vv_ambient_f32_from_u32(uint64_t value, uint64_t *result)
{
    *result = vv_ieee_bits32((float)(uint32_t)value);
    return true;
}

static inline bool vv_ambient_f32_from_i32(uint64_t value, uint64_t *result)
{
    const uint32_t bits = (uint32_t)value;
    int32_t integer;
    memcpy(&integer, &bits, sizeof integer);
    *result = vv_ieee_bits32((float)integer);
    return true;
}

static inline bool vv_ambient_f32_mul(uint64_t left, uint64_t right, uint64_t *result)
{
    *result = vv_ieee_bits32(vv_ieee_f32(left) * vv_ieee_f32(right));
    return true;
}

static inline bool vv_ambient_f32_trunc_i32(uint64_t bits, uint64_t *result)
{
    *result = (int32_t)vv_ieee_f32(bits);
    return true;
}

#endif

