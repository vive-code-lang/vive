/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_NATIVE_ENV_H
#define VIVE_IEEE_NATIVE_ENV_H

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
#pragma STDC FENV_ACCESS ON
#pragma STDC FP_CONTRACT OFF
_Static_assert(sizeof(float) == 4 && sizeof(double) == 8 && FLT_RADIX == 2 &&
               FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && FLT_MAX_EXP == 128 &&
               DBL_MAX_EXP == 1024 && FLT_EVAL_METHOD == 0, "binary32/64 target");
#ifdef __FAST_MATH__
#error "exact scalar probe requires strict floating-point flags"
#endif

static float as32(uint32_t u) { float f; memcpy(&f,&u,sizeof(f)); return f; }
static uint32_t bits32(float f) { uint32_t u; memcpy(&u,&f,sizeof(u)); return u; }
static double as64(uint64_t u) { double f; memcpy(&f,&u,sizeof(f)); return f; }
static uint64_t bits64(double f) { uint64_t u; memcpy(&u,&f,sizeof(u)); return u; }

/* Check the calling thread without changing its environment. */
static int vive_fp_admitted(FILE *report)
{
    if (fegetround() != FE_TONEAREST) return 0;
#if defined(__x86_64__)
    unsigned csr = _mm_getcsr();
    uint16_t cw;
    __asm__ volatile("fnstcw %0" : "=m"(cw));
    if (report) fprintf(report,"x86_64 MXCSR=%#x x87CW=%#x, FE_TONEAREST\n",csr,cw);
    return (csr & (0x8040u|0x6000u)) == 0 && (csr & 0x1f80u) == 0x1f80u &&
           (cw & 0x0c3fu) == 0x003fu;
#elif defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (report) fprintf(report,"aarch64 FPCR=%#" PRIx64 ", FE_TONEAREST\n",fpcr);
    return !(fpcr & ((UINT64_C(1)<<24)|(UINT64_C(3)<<22)|0x9f00u|3u));
#else
    return 0;
#endif
}
#endif
