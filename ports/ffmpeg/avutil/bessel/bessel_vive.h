/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_BESSEL_H
#define VIVE_AVUTIL_BESSEL_H
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

bool vive_bessel_i0(uint64_t x, uint64_t *result);

static inline bool vive_bessel_exp(uint64_t raw, uint64_t *result)
{
    double x;
    memcpy(&x, &raw, sizeof(x));
    x = exp(x);
    memcpy(result, &x, sizeof(x));
    return true;
}
#endif
