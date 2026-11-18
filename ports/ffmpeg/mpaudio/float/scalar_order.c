/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Build-time probe for the compiler options used by FFmpeg's scalar DSP. */
#include <stdint.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
#include <stdio.h>
#include <string.h>
#include "fenv/antialias_order.h"

static float negative_dot(const float *x, const float *y)
{
    float sum = 0;
#define TAP(i) sum -= x[i] * y[i]
    TAP(0); TAP(1); TAP(2); TAP(3); TAP(4); TAP(5); TAP(6); TAP(7);
#undef TAP
    return sum;
}

/* Keep the dot product compiled for arbitrary inputs, like the DSP callback. */
static float (*volatile window_dot)(const float *, const float *) = negative_dot;

/* Clang may compile 0-p0-p1 as (-w1)*x1 - p0. Directed rounding
 * distinguishes this prefix from negating an already rounded product. */
static unsigned split_negative_prefix(int *alias_order)
{
    float x[8] = {0}, y[8] = {0};
    x[1] = 1 + 0x1p-13f;
    y[1] = 1 - 0x1p-13f;
#if defined(__x86_64__)
    unsigned original = _mm_getcsr();
    _mm_setcsr((original & ~0x6000u) | 0x4000u);
#elif defined(__aarch64__)
    uint64_t original;
    __asm__ volatile("mrs %0, fpcr" : "=r"(original));
    uint64_t upward = (original & ~(UINT64_C(3) << 22)) | (UINT64_C(1) << 22);
    __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(upward) : "memory");
#else
    return 0;
#endif
    *alias_order = mpa_aa_order_upward();
    float sample = window_dot(x, y);
    uint32_t bits;
    memcpy(&bits, &sample, sizeof(bits));
#if defined(__x86_64__)
    _mm_setcsr(original);
#elif defined(__aarch64__)
    __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(original) : "memory");
#endif
    return bits == UINT32_C(0xbf7fffff);
}

int main(int argc, char **argv)
{
    volatile float one = 1, zero = 0;
    volatile float a = 1 + 0x1p-13f, b = 1 - 0x1p-13f;
    float x[8], y[8];
    for (int i = 0; i < 8; ++i) {
        x[i] = zero;
        y[i] = i == 1 ? -one : one;
    }
    /* Mixed signs distinguish negating a completed dot from summing -products
       even when every input sample is zero. */
    float dot = window_dot(x, y);
    uint32_t bits;
    memcpy(&bits, &dot, sizeof(bits));
    /* The exact product lies closer to 1 than either neighboring float. */
    int fused = a * b - one != 0;
    printf("%d %u", fused, bits >> 31);
    if (argc > 1) {
        int alias_order = -1;
        unsigned prefix = split_negative_prefix(&alias_order);
        printf(" %u %d", !fused && prefix, alias_order);
    }
    putchar('\n');
}
