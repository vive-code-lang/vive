/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_circle_bits(uint64_t, uint64_t *, uint64_t *);
bool vive_position_bits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

static uint32_t float_bits(float x)
{
    uint32_t raw;
    memcpy(&raw, &x, sizeof(raw));
    return raw;
}

static uint64_t double_bits(double x)
{
    uint64_t raw;
    memcpy(&raw, &x, sizeof(raw));
    return raw;
}

/* Write the two libm calls in the same native function, as in the caller. */
static __attribute__((noinline)) void reference(float angle, float *sine, float *cosine)
{
    *sine = sinf(angle);
    *cosine = cosf(angle);
}

int main(void)
{
    uint32_t state = 811;
    for (unsigned i = 0; i < 4097; ++i) {
        state = state * 1664525u + 1013904223u;
        float angle = i ? (float)(int32_t)state / 0x1p27f : 0x1p-12f;
        float sine, cosine;
        uint64_t s, c;
        reference(angle, &sine, &cosine);
        if (!vive_circle_bits(float_bits(angle), &s, &c) ||
            s != float_bits(sine) || c != float_bits(cosine)) {
            fprintf(stderr, "paired results differ at angle %a\n", (double)angle);
            return 1;
        }
    }

    double x = -1.125, y = 4.75;
    float z = 0.4375f;
    uint64_t a = 0, b = 0, c = 0;
    if (!vive_position_bits(double_bits(x), double_bits(y), 123, float_bits(z), &a, &b, &c) ||
        a != double_bits(y + 123) || b != double_bits(x * y + z) || c != double_bits(x - 123))
        return 2;
    if (vive_position_bits(double_bits(x), double_bits(y), UINT64_C(1) << 32, float_bits(z), &a, &b, &c) ||
        a != double_bits(y + 123) || b != double_bits(x * y + z) || c != double_bits(x - 123))
        return 3;
    puts("4097 sine/cosine pairs and a three-result mixed-input call matched");
    return 0;
}
