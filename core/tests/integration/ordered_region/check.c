/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_dot(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_windows(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                  uint64_t, uint64_t, uint64_t *);
double ordered_dot_reference(const double *, const double *, uint64_t);
double windows_reference(const double *, const double *, double *, uint64_t, uint64_t);

static uint64_t bits(double value)
{
    uint64_t u;
    memcpy(&u, &value, sizeof(u));
    return u;
}

int main(void)
{
    enum { rows = 5, width = 39, n = rows * width };
    double x[n], y[n], expected[rows * 2], actual[rows * 2];
    uint64_t seed = UINT64_C(39829);
    for (unsigned i = 0; i < n * 2; ++i) {
        seed = seed * UINT64_C(6364136223846793005) + 1;
        uint64_t u = (seed & UINT64_C(0x800fffffffffffff)) | UINT64_C(0x3fe0000000000000);
        memcpy((i < n ? x : y) + i % n, &u, sizeof(u));
    }
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned k = 0; k < sizeof(modes) / sizeof(*modes); ++k) {
        assert(fesetround(modes[k]) == 0);
        uint64_t got = 0;
        assert(vive_dot((uint8_t *)x, sizeof(x), (uint8_t *)y, sizeof(y), n, &got));
        assert(got == bits(ordered_dot_reference(x, y, n)));
        double want = windows_reference(x, y, expected, rows, width);
        assert(vive_windows((uint8_t *)x, sizeof(x), (uint8_t *)y, sizeof(y),
                            (uint8_t *)actual, sizeof(actual), rows, width, &got));
        assert(got == bits(want) && !memcmp(actual, expected, sizeof(actual)));
        memset(actual, 0, sizeof(actual));
        got = 99;
        /* A short third row must leave the first two completed rows observable. */
        assert(!vive_windows((uint8_t *)x, (2 * width + 1) * sizeof(double),
                             (uint8_t *)y, sizeof(y), (uint8_t *)actual, sizeof(actual), rows, width, &got));
        assert(got == 99 && !memcmp(actual, expected, 2 * sizeof(double)) && actual[2] == 0.);
    }
    assert(fesetround(FE_TONEAREST) == 0);
    puts("ordered dot, nested and consecutive folds, and partial writes match in four rounding modes");
}
