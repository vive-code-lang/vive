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
#define VV_IEEE_STRICT_BEGIN _Pragma("float_control(precise,on,push)") _Pragma("STDC FENV_ACCESS ON") _Pragma("STDC FP_CONTRACT OFF")
#define VV_IEEE_STRICT_END _Pragma("STDC FENV_ACCESS OFF") _Pragma("float_control(pop)")
#elif defined(__GNUC__)
#define VV_IEEE_STRICT_BEGIN _Pragma("GCC push_options") _Pragma("GCC optimize (\"no-fast-math\",\"rounding-math\",\"fp-contract=off\")")
#define VV_IEEE_STRICT_END _Pragma("GCC pop_options")
#else
#define VV_IEEE_STRICT_BEGIN _Pragma("STDC FENV_ACCESS ON") _Pragma("STDC FP_CONTRACT OFF")
#define VV_IEEE_STRICT_END _Pragma("STDC FENV_ACCESS DEFAULT") _Pragma("STDC FP_CONTRACT DEFAULT")
#endif
VV_IEEE_STRICT_BEGIN
#ifdef __cplusplus
#define VV_IEEE_ASSERT static_assert
#else
#define VV_IEEE_ASSERT _Static_assert
#endif
VV_IEEE_ASSERT(sizeof(float) == 4 && sizeof(double) == 8 && FLT_RADIX == 2 &&
               FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && FLT_MAX_EXP == 128 &&
               DBL_MAX_EXP == 1024 && (FLT_EVAL_METHOD == 0 || FLT_EVAL_METHOD == 16), "Vive binary32/64 target");

/* Clang lowers the elementwise builtin to a constrained square root under
   FENV_ACCESS. A libm call annotated const can disappear when only its
   exception flags are observed, even inside a precise arithmetic scope.
   Keep the library call when it must also set errno on a domain error. */
#if defined(__clang__)
#if __has_builtin(__builtin_elementwise_sqrt)
#define VV_IEEE_DOMAIN_SQRT32 __builtin_elementwise_sqrt
#define VV_IEEE_DOMAIN_SQRT64 __builtin_elementwise_sqrt
#endif
#endif
#ifndef VV_IEEE_DOMAIN_SQRT32
#define VV_IEEE_DOMAIN_SQRT32 sqrtf
#define VV_IEEE_DOMAIN_SQRT64 sqrt
#endif
#if defined(__NO_MATH_ERRNO__)
#define VV_IEEE_SQRT32 VV_IEEE_DOMAIN_SQRT32
#define VV_IEEE_SQRT64 VV_IEEE_DOMAIN_SQRT64
#else
#define VV_IEEE_SQRT32 sqrtf
#define VV_IEEE_SQRT64 sqrt
#endif

/* A native expression and its caller can have different FP evaluation modes.
   Keep representation changes in the caller: even an always_inline function
   can become a real call across that boundary in Clang. */
#if defined(__has_builtin)
#if __has_builtin(__builtin_bit_cast)
#define VV_IEEE_HAS_BIT_CAST 1
#endif
#endif
#ifdef VV_IEEE_HAS_BIT_CAST
#define vv_ieee_f32(bits) __builtin_bit_cast(float, (uint32_t)(bits))
#define vv_ieee_f64(bits) __builtin_bit_cast(double, (uint64_t)(bits))
#define vv_ieee_bits32(value) __builtin_bit_cast(uint32_t, (float)(value))
#define vv_ieee_bits64(value) __builtin_bit_cast(uint64_t, (double)(value))
#undef VV_IEEE_HAS_BIT_CAST
#else
#if defined(__GNUC__)
#define VV_IEEE_BITCAST static inline __attribute__((always_inline))
#else
#define VV_IEEE_BITCAST static inline
#endif
VV_IEEE_BITCAST float vv_ieee_f32(uint32_t bits) {
    float value; memcpy(&value,&bits,sizeof(value)); return value;
}
VV_IEEE_BITCAST double vv_ieee_f64(uint64_t bits) {
    double value; memcpy(&value,&bits,sizeof(value)); return value;
}
VV_IEEE_BITCAST uint32_t vv_ieee_bits32(float value) {
    uint32_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}
VV_IEEE_BITCAST uint64_t vv_ieee_bits64(double value) {
    uint64_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}
#undef VV_IEEE_BITCAST
#endif

/* GCC can sink arithmetic past a later refusal even with rounding-math.
   Keep its status effects at the call site when the result becomes dead.
   Let the compiler choose a register, memory or an immediate operand. */
#if defined(__GNUC__) && !defined(__clang__)
#define VV_IEEE_OBSERVE(value) __asm__ __volatile__("" : : "g"(value))
#else
#define VV_IEEE_OBSERVE(value) ((void)(value))
#endif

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
#define VV_IEEE_NATIVE_BEGIN VV_IEEE_STRICT_END
#define VV_IEEE_NATIVE_END VV_IEEE_STRICT_BEGIN
#if defined(__clang__) || defined(__GNUC__)
#define VV_IEEE_NATIVE_LEAF __attribute__((noinline))
#else
#define VV_IEEE_NATIVE_LEAF
#endif

#include "ieee_half.h"
#undef VV_IEEE_ASSERT
#include "ieee_control.h"
#include "ieee_lanes.h"
VV_IEEE_STRICT_END
#endif
