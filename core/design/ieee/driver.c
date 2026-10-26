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
#include "native_env.h"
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

static void force_control(const char *name)
{
    if (!strcmp(name,"upward")) { fesetround(FE_UPWARD); return; }
    if (strcmp(name,"flush")) return;
#if defined(__x86_64__)
    _mm_setcsr(_mm_getcsr() | (1u<<15));
#elif defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    fpcr |= UINT64_C(1)<<24;
    __asm__ volatile("msr fpcr, %0\n\tisb" :: "r"(fpcr) : "memory");
#endif
}

#endif

int main(int argc, char **argv)
{
#ifdef USE_SOFTFLOAT
    softfloat_roundingMode = softfloat_round_near_even;
    softfloat_detectTininess = softfloat_tininess_afterRounding;
#else
    if (argc == 2) force_control(argv[1]);
    if (!vive_fp_admitted(stderr)) {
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
