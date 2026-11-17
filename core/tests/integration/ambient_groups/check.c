/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <errno.h>
#include <limits.h>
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

bool vive_below_bits(uint64_t, uint64_t, uint64_t *);
bool vive_envelope_bits(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
typedef struct { bool match; double selected; } Envelope;

static __attribute__((noinline)) bool reference_below(double a, double b)
{
    return a < b;
}

static __attribute__((noinline)) Envelope reference_envelope(double a, double b, double c)
{
    return (Envelope){a < b && !(b < c), a == b ? b : c};
}

static int predicates(void)
{
    const uint64_t cases[] = {0, UINT64_C(0x8000000000000000), UINT64_C(0x3ff0000000000000),
                              UINT64_C(0xbff0000000000000), UINT64_C(0x7ff8000000000042),
                              UINT64_C(0x7ff000000000007b)};
    const unsigned count = sizeof(cases) / sizeof(*cases);
    for (unsigned i = 0; i < count; i++) {
        for (unsigned j = 0; j < count; j++) {
            uint64_t x = cases[i], y = cases[j], z = cases[(i + j + 1) % count];
            double a, b, c;
            memcpy(&a, &x, sizeof(a));
            memcpy(&b, &y, sizeof(b));
            memcpy(&c, &z, sizeof(c));
            feclearexcept(FE_ALL_EXCEPT);
            volatile bool expected = reference_below(a, b);
            int flags = fetestexcept(FE_ALL_EXCEPT);
            uint64_t match, selected;
            feclearexcept(FE_ALL_EXCEPT);
            if (!vive_below_bits(x, y, &match) || match != expected ||
                fetestexcept(FE_ALL_EXCEPT) != flags) return 1;
            feclearexcept(FE_ALL_EXCEPT);
            volatile Envelope e = reference_envelope(a, b, c);
            flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            if (!vive_envelope_bits(x, y, z, &match, &selected) ||
                match != e.match || selected != double_bits(e.selected) ||
                fetestexcept(FE_ALL_EXCEPT) != flags) return 2;
        }
    }
    return 0;
}

bool vive_scaled_bits(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

void reference_scale(float, double, int, float *, double *);

static bool exponent_calls(void)
{
    const int exponents[] = {INT_MIN, -1075, -149, -1, 0, 1, 24, 128, 1024, INT_MAX};
    const double values[] = {0.0, -0.0, 0.625, -1.5, INFINITY};
    for (size_t i = 0; i < sizeof(values) / sizeof(*values); ++i) {
        for (size_t j = 0; j < sizeof(exponents) / sizeof(*exponents); ++j) {
            uint64_t a, b;
            float expect_small;
            double expect_wide;
            float x = (float)values[i];
            int n = exponents[j];
            feclearexcept(FE_ALL_EXCEPT); errno = EDOM;
            reference_scale(x, values[i], n, &expect_small, &expect_wide);
            int error = errno, flags = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT); errno = EDOM;
            if (!vive_scaled_bits(float_bits(x), double_bits(values[i]), (uint64_t)(int64_t)n, &a, &b) ||
                a != float_bits(expect_small) || b != double_bits(expect_wide) || errno != error || fetestexcept(FE_ALL_EXCEPT) != flags)
                return false;
        }
    }
    uint64_t a = 123, b = 456;
    return !vive_scaled_bits(float_bits(1), double_bits(1), UINT64_C(0x80000000), &a, &b) &&
           a == 123 && b == 456;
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
    if (predicates()) return 4;
    if (!exponent_calls()) return 5;
    puts("4097 sine/cosine pairs, mixed result tuples and 72 native predicate observations and 50 signed-exponent pairs matched");
    return 0;
}
