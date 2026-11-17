/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <math.h>

/* The client calls both independently compiled workers through a public ABI.
 * This lets it observe errno after the system math library returns. */
void reference_scale(float small, double wide, int exponent, float *a, double *b)
{
    *a = ldexpf(small, exponent);
    *b = scalbn(wide, exponent);
}
