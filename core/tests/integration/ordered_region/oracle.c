/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>

#if defined(__GNUC__) && !defined(__clang__)
__attribute__((optimize("no-tree-loop-vectorize")))
#endif
__attribute__((noinline)) double ordered_dot_reference(const double *x, const double *y, uint64_t n)
{
    double sum = 0;
#ifdef __clang__
#pragma clang loop vectorize(disable) interleave(disable)
#endif
    for (uint64_t i = 0; i < n; ++i)
        sum += x[i] * y[i];
    return sum;
}

__attribute__((noinline)) static double scalar_step(double sum, double x, double y)
{
    return sum + x * y;
}

double windows_reference(const double *x, const double *y, double *out, uint64_t rows, uint64_t width)
{
    for (uint64_t row = 0; row < rows; ++row) {
#ifdef __clang__
        out[row] = ordered_dot_reference(x + row * width, y + row * width, width);
#else
        double sum = 0;
        for (uint64_t i = 0; i < width; ++i)
            sum = scalar_step(sum, x[row * width + i], y[row * width + i]);
        out[row] = sum;
#endif
    }
    for (uint64_t row = 0; row < rows; ++row)
        out[rows + row] = x[row] * x[row];
#ifdef __clang__
    return ordered_dot_reference(out, out + rows, rows);
#else
    double sum = 0;
    for (uint64_t i = 0; i < rows; ++i)
        sum = scalar_step(sum, out[i], out[rows + i]);
    return sum;
#endif
}
