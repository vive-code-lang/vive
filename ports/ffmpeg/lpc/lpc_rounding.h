/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LPC_ROUNDING_H
#define VIVE_LPC_ROUNDING_H
#include <fenv.h>
#include "libavutil/attributes.h"

/* A compiler may decompose an ordered reduction into rounded vector
 * products and a fused scalar tail. Measure the first separately rounded
 * prefix with the same build flags and scalar expression as the library. */
static av_noinline double vive_lpc_dot(const double *a, const double *b,
                                             int length, double initial)
{
    for (int i = 0; i < length; i++)
        initial += a[i] * b[i];
    return initial;
}

static inline unsigned vive_lpc_build_mode(void)
{
    volatile double a = 1.0 + 0x1p-27, b = 1.0 - 0x1p-27;
    fenv_t saved;
    feholdexcept(&saved);
    fesetround(FE_TONEAREST);
    unsigned contracted = (a * b - 1.0) != 0.0;
    unsigned mode = contracted * (8 | 32);
    if (contracted) {
        double left[32] = {a}, right[32] = {b};
        for (int size = 2; size <= 32; size++) {
            if (vive_lpc_dot(left, right, size, -1.0) == 0.0) {
                mode |= (unsigned)size << 16;
                break;
            }
        }
    }
    fesetenv(&saved);
    return mode;
}
#endif
