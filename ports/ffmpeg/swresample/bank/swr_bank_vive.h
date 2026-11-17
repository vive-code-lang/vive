/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_BANK_H
#define VIVE_SWR_BANK_H

#include <fenv.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* FFmpeg's public Bessel entry and C long-width rounding are native ABI. */
double av_bessel_i0(double x);

static inline uint64_t vswr_double_bits(double x)
{
    uint64_t bits;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static inline double vswr_as_double(uint64_t bits)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

static inline bool vswr_bank_i0(uint64_t x, uint64_t *out)
{
    *out = vswr_double_bits(av_bessel_i0(vswr_as_double(x)));
    return true;
}
static inline bool vswr_bank_near_f32(uint64_t x, uint64_t *out)
{
    uint32_t bits = (uint32_t)x;
    float value;
    memcpy(&value, &bits, sizeof(value));
    *out = (uint64_t)lrintf(value);
    return true;
}
static inline bool vswr_bank_near_f64(uint64_t x, uint64_t *out)
{
    *out = (uint64_t)llrint(vswr_as_double(x));
    return true;
}

/* Evaluate the same source expression with FFmpeg's selected contraction
 * mode. The exact product is 1-2^-54, halfway between 1 and its predecessor. */
static inline uint64_t vswr_bank_contracts(void)
{
    fenv_t saved;
    feholdexcept(&saved);
    volatile double x = 1.0 + 0x1p-27, y = 1.0 - 0x1p-27;
    volatile double difference = x * y - 1.0;
    fesetenv(&saved);
    return difference == -0x1p-54;
}

bool vive_swr_bank_build(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_swr_bank_rows(uint64_t, uint64_t *);
bool vive_swr_bank_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_bank_clock(uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_bank_expand(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_bank_same(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *);
#endif
