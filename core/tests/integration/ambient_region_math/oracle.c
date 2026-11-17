/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <math.h>
#include <stddef.h>

/* A fully admitted region follows the host compiler's native array loop. */
void reference_power(double *dst, const double *src, size_t count)
{
    for (size_t i=0; i<count; i++) {
        double x=src[i];
        dst[i] = x < 0 ? pow(x, 0.45) : x+1;
    }
}

void reference_pivot(double *dst, const double *src, size_t count)
{
    for (size_t i=0; i<count; i++) dst[i] = sqrt(src[i] < 0.001 ? 1.0 : src[i]);
}
