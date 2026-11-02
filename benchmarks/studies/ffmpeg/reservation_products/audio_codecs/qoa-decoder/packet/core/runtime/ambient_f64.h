/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AMBIENT_F64_H
#define VIVE_AMBIENT_F64_H
#include "ieee.h"

static inline bool vv_ambient_f64_add(uint64_t left, uint64_t right, uint64_t *result)
{
    *result = vv_ieee_bits64(vv_ieee_f64(left) + vv_ieee_f64(right));
    return true;
}

static inline bool vv_ambient_f64_subtract(uint64_t left, uint64_t right, uint64_t *result)
{
    *result = vv_ieee_bits64(vv_ieee_f64(left) - vv_ieee_f64(right));
    return true;
}

static inline bool vv_ambient_f64_multiply(uint64_t left, uint64_t right, uint64_t *result)
{
    *result = vv_ieee_bits64(vv_ieee_f64(left) * vv_ieee_f64(right));
    return true;
}

static inline bool vv_ambient_f64_divide(uint64_t left, uint64_t right, uint64_t *result)
{
    *result = vv_ieee_bits64(vv_ieee_f64(left) / vv_ieee_f64(right));
    return true;
}

static inline bool vv_ambient_f64_sqrt(uint64_t bits, uint64_t *result)
{
    *result = vv_ieee_bits64(sqrt(vv_ieee_f64(bits)));
    return true;
}

static inline bool vv_ambient_f64_from_i32(uint64_t value, uint64_t *result)
{
    *result = vv_ieee_bits64((double)(int32_t)value);
    return true;
}
static inline bool vv_ambient_f64_trunc_i32(uint64_t bits, uint64_t *result)
{
    *result = (int32_t)vv_ieee_f64(bits);
    return true;
}
#endif
