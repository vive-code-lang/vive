/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Independent Berkeley SoftFloat oracle or a hardware admission probe. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef USE_SOFTFLOAT
#include "softfloat.h"
#else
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
#endif

enum Op { BITS, NEG, ADD, SUB, MUL, DIV, FMA, U64, FROM32, FROM64 };
static const char *names[] = {"bits","neg","add","sub","mul","div","fma","u64","from32","from64"};

#ifdef USE_SOFTFLOAT
static uint64_t scalar32(enum Op op, uint64_t x, uint64_t y, uint64_t z)
{
    float32_t a = {(uint32_t)x}, b = {(uint32_t)y}, c = {(uint32_t)z};
    switch (op) {
    case ADD: return f32_add(a,b).v;
    case SUB: return f32_sub(a,b).v;
    case MUL: return f32_mul(a,b).v;
    case DIV: return f32_div(a,b).v;
    case FMA: return f32_mulAdd(a,b,c).v;
    case U64: return ui64_to_f32(x).v;
    case FROM64: return f64_to_f32((float64_t){x}).v;
    default: abort();
    }
}

static uint64_t scalar64(enum Op op, uint64_t x, uint64_t y, uint64_t z)
{
    float64_t a = {x}, b = {y}, c = {z};
    switch (op) {
    case ADD: return f64_add(a,b).v;
    case SUB: return f64_sub(a,b).v;
    case MUL: return f64_mul(a,b).v;
    case DIV: return f64_div(a,b).v;
    case FMA: return f64_mulAdd(a,b,c).v;
    case U64: return ui64_to_f64(x).v;
    case FROM32: return f32_to_f64((float32_t){(uint32_t)x}).v;
    default: abort();
    }
}
#else
static float as32(uint32_t u) { float f; memcpy(&f,&u,sizeof(f)); return f; }
static uint32_t bits32(float f) { uint32_t u; memcpy(&u,&f,sizeof(u)); return u; }
static double as64(uint64_t u) { double f; memcpy(&f,&u,sizeof(f)); return f; }
static uint64_t bits64(double f) { uint64_t u; memcpy(&u,&f,sizeof(u)); return u; }

static uint64_t scalar32(enum Op op, uint64_t x, uint64_t y, uint64_t z)
{
    float a = as32(x), b = as32(y), c = as32(z);
    switch (op) {
    case ADD: return bits32(a+b);
    case SUB: return bits32(a-b);
    case MUL: return bits32(a*b);
    case DIV: return bits32(a/b);
    case FMA: return bits32(fmaf(a,b,c));
    case U64: return bits32((float)x);
    case FROM64: return bits32((float)as64(x));
    default: abort();
    }
}

static uint64_t scalar64(enum Op op, uint64_t x, uint64_t y, uint64_t z)
{
    double a = as64(x), b = as64(y), c = as64(z);
    switch (op) {
    case ADD: return bits64(a+b);
    case SUB: return bits64(a-b);
    case MUL: return bits64(a*b);
    case DIV: return bits64(a/b);
    case FMA: return bits64(fma(a,b,c));
    case U64: return bits64((double)x);
    case FROM32: return bits64((double)as32(x));
    default: abort();
    }
}

static int admitted(const char *control)
{
    if (!strcmp(control,"upward") && fesetround(FE_UPWARD)) return 0;
    if (fegetround() != FE_TONEAREST) return 0;
#if defined(__x86_64__)
    unsigned csr = _mm_getcsr();
    uint16_t cw;
    __asm__ volatile("fnstcw %0" : "=m"(cw));
    if (!strcmp(control,"flush")) { _mm_setcsr(csr | (1u<<15)); csr = _mm_getcsr(); }
    fprintf(stderr,"x86_64 MXCSR=%#x x87CW=%#x, FE_TONEAREST\n",csr,cw);
    return (csr & (0x8040u|0x6000u)) == 0 && (csr & 0x1f80u) == 0x1f80u &&
           (cw & 0x0c3fu) == 0x003fu;
#elif defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (!strcmp(control,"flush")) {
        fpcr |= UINT64_C(1)<<24;
        __asm__ volatile("msr fpcr, %0\n\tisb" :: "r"(fpcr) : "memory");
        __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    }
    fprintf(stderr,"aarch64 FPCR=%#" PRIx64 ", FE_TONEAREST\n",fpcr);
    return !(fpcr & ((UINT64_C(1)<<24)|(UINT64_C(3)<<22)|0x9f00u|3u));
#else
    return 0;
#endif
}
#endif

int main(int argc, char **argv)
{
#ifdef USE_SOFTFLOAT
    softfloat_roundingMode = softfloat_round_near_even;
    softfloat_detectTininess = softfloat_tininess_afterRounding;
#else
    if (!admitted(argc == 2 ? argv[1] : "")) {
        fputs("native floating-point environment refused\n",stderr);
        return 2;
    }
#endif
    unsigned width;
    char name[12];
    uint64_t x,y,z;
    while (scanf("%u %11s %" SCNu64 " %" SCNu64 " %" SCNu64, &width,name,&x,&y,&z)==5) {
        unsigned i;
        for (i=0; i<sizeof(names)/sizeof(*names); ++i) if (!strcmp(name,names[i])) break;
        uint64_t raw;
        if (i == BITS) raw = x;
        else if (i == NEG) raw = x ^ (UINT64_C(1)<<(width-1));
        else raw = width == 32 ? scalar32(i,x,y,z) : scalar64(i,x,y,z);
        printf("%" PRIu64 "\n",width == 32 ? (uint32_t)raw : raw);
    }
    return ferror(stdin) || ferror(stdout);
}
