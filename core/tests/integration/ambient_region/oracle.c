/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>

void reference_less(const float *a, const float *b, uint32_t *restrict out, uint64_t n)
{
    for (uint64_t i = 0; i < n; ++i) out[i] = a[i] < b[i];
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

void reference_projection(float *out, const float *in, uint64_t count, uint64_t first,
                          uint64_t initial, int64_t base, uint64_t divisor)
{
    for (uint64_t i = 0; i < count; i++) {
        out[i] = in[i] * (float)(int32_t)(uint32_t)(first + i) + (float)(uint32_t)(initial + i)
                 + (float)base / (float)divisor;
    }
}
