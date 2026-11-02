/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_H
#define VIVE_IEEE_H

#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <fenv.h>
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

/* Clang honors FENV_ACCESS for a plain comparison, including when its
   result is discarded. GCC needs an observable unordered arm. */
#if defined(__clang__)
#define VV_IEEE_LT(a, b) ((a) < (b))
#else
static inline bool vv_ieee_unordered(void) {
    feraiseexcept(FE_INVALID);
    return false;
}
#define VV_IEEE_LT(a, b) (isunordered((a), (b)) ? vv_ieee_unordered() : (a) < (b))
#endif
static inline bool vv_ieee_lt32(float a, float b) { return VV_IEEE_LT(a, b); }
static inline bool vv_ieee_lt64(double a, double b) { return VV_IEEE_LT(a, b); }
#undef VV_IEEE_LT

/* An admitted synchronous export owns the thread's FP controls. Foreign calls
   can change them. Restore the controls on both exits, before continuing. */
#if defined(__x86_64__)
#include <xmmintrin.h>
typedef struct { unsigned mxcsr; uint16_t cw; } vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) {
    vv_ieee_control c = {.mxcsr = _mm_getcsr()};
    __asm__ volatile("fnstcw %0" : "=m"(c.cw));
    return c;
}
static inline bool vv_ieee_admitted(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80u) return false;
    /* Clang may append FWAIT to strict inline assembly. Branch out of the
       no-wait read before that instruction if an x87 exception is unmasked. */
    uint16_t cw;
    uint16_t bits;
    __asm__ goto("fnstcw %[cw]\n\t"
                 "mov{w %[cw],%[bits]| %[bits],%[cw]}\n\t"
                 "and{w $0x0c3f,%[bits]| %[bits],0x0c3f}\n\t"
                 "cmp{w $0x003f,%[bits]| %[bits],0x003f}\n\t"
                 "jne %l[refused]"
                 : [cw] "=m"(cw), [bits] "=&r"(bits) : : "cc" : refused);
    return true;
refused:
    return false;
}
static inline void vv_ieee_restore(vv_ieee_control c) {
    unsigned flags = _mm_getcsr() & 0x3fu;
    _mm_setcsr((c.mxcsr & ~0x3fu) | flags);
    /* A foreign callee can return with an exception pending and unmasked.
       FNSTENV masks it without clearing its sticky flag before FLDCW. */
    unsigned char environment[28];
    __asm__ volatile("fnstenv %0\n\tfldcw %1" : "=&m"(environment) : "m"(c.cw) : "memory");
}
#elif defined(__aarch64__)
typedef uint64_t vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) {
    uint64_t c;
    __asm__ volatile("mrs %0, fpcr" : "=r"(c));
    return c;
}
static inline bool vv_ieee_admitted(void) {
    return !(vv_ieee_save() & ((UINT64_C(1)<<24)|(UINT64_C(3)<<22)|0x9f00u|3u));
}
static inline void vv_ieee_restore(vv_ieee_control c) {
    __asm__ volatile("msr fpcr, %0\n\tisb" :: "r"(c) : "memory");
}
#else
typedef unsigned vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) { return 0; }
static inline bool vv_ieee_admitted(void) { return false; }
static inline void vv_ieee_restore(vv_ieee_control c) { (void)c; }
#endif
#endif
