/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <math.h>
typedef struct { double cell[75]; } PolynomialBasis;

void fill_basis(PolynomialBasis *a, PolynomialBasis *b)
{
    for (int degree = 0; degree < 5; degree++)
        for (int band = 0; band < 15; band++)
            a->cell[degree * 15 + band] = pow(band, degree);
    for (int band = 0; band < 15; band++)
        for (int degree = 0; degree < 5; degree++)
            b->cell[band * 5 + degree] = pow(band, degree);
}

void fill_flat(double *a, double *b)
{
    for (int degree = 0; degree < 5; degree++)
        for (int band = 0; band < 15; band++)
            a[degree * 15 + band] = pow(band, degree);
    for (int band = 0; band < 15; band++)
        for (int degree = 0; degree < 5; degree++)
            b[band * 5 + degree] = pow(band, degree);
}
