/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stddef.h>
#include <stdint.h>

void reference_magnitude(float *cell, float x)
{
    *cell += x >= 0 ? x : -x;
}

float reference_relative_sample(const float *samples, uint64_t i, float total)
{
    return total / (samples[i] >= 0 ? samples[i] : -samples[i]);
}

void reference_energy(double *output, const double *samples, uint64_t rows, uint64_t width)
{
    for (uint64_t row = 0; row < rows; row++) {
        double sum = 0;
        for (uint64_t col = 0; col < width; col++) {
            double x = samples[row * width + col];
            sum += x * x;
        }
        output[row] = sum;
    }
}

/* The ordinary checked worker calls this scalar expression separately. */
__attribute__((noinline)) double reference_one(double sum, double x)
{
    return sum + x * x;
}

void reference_precision_window(double *out, const double *in, size_t count)
{
    for (size_t i = 0; i < count; ++i)
        out[i] = (double)(float)in[i];
}
