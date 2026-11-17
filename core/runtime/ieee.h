/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_H
#define VIVE_IEEE_H

#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <float.h>
#include <math.h>
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "Vive floating point requires strict IEEE arithmetic"
#endif
#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC optimize ("no-fast-math","rounding-math","fp-contract=off")
#endif
_Static_assert(sizeof(float) == 4 && sizeof(double) == 8 && FLT_RADIX == 2 &&
               FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && FLT_MAX_EXP == 128 &&
               DBL_MAX_EXP == 1024 && (FLT_EVAL_METHOD == 0 || FLT_EVAL_METHOD == 16), "Vive binary32/64 target");

static inline float vv_ieee_f32(uint32_t bits) {
    float value; memcpy(&value,&bits,sizeof(value)); return value;
}
static inline double vv_ieee_f64(uint64_t bits) {
    double value; memcpy(&value,&bits,sizeof(value)); return value;
}
static inline uint32_t vv_ieee_bits32(float value) {
    uint32_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}
static inline uint64_t vv_ieee_bits64(double value) {
    uint64_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}

/* Scope contraction to a single authored ambient expression. */
#if defined(__clang__)
#define VV_IEEE_CONTRACT_BEGIN _Pragma("STDC FP_CONTRACT DEFAULT")
#define VV_IEEE_CONTRACT_END _Pragma("STDC FP_CONTRACT OFF")
#elif defined(__GNUC__)
#define VV_IEEE_CONTRACT_BEGIN _Pragma("GCC push_options") _Pragma("GCC reset_options") _Pragma("GCC optimize (\"no-fast-math\",\"rounding-math\")")
#define VV_IEEE_CONTRACT_END _Pragma("GCC pop_options")
#else
#define VV_IEEE_CONTRACT_BEGIN _Pragma("STDC FP_CONTRACT DEFAULT")
#define VV_IEEE_CONTRACT_END _Pragma("STDC FP_CONTRACT OFF")
#endif

#include "ieee_control.h"
#include "ieee_lanes.h"
#endif
