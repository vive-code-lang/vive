/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Build-time probe for the compiler options used by FFmpeg's scalar DSP. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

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

int main(void)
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
    printf("%d %u\n", a * b - one != 0, bits >> 31);
}
