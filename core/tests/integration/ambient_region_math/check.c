/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef bool (*Map)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
typedef void (*Reference)(double *, const double *, size_t);
#define DECLARE(name) \
    bool vive_##name##_le(const uint8_t *, size_t, uint8_t *, size_t, uint64_t); \
    bool vive_##name##_be(const uint8_t *, size_t, uint8_t *, size_t, uint64_t); \
    void reference_##name(double *, const double *, size_t); \
    bool vive_scalar_##name##_le(const uint8_t *, size_t, uint8_t *, size_t, uint64_t); \
    bool vive_scalar_##name##_be(const uint8_t *, size_t, uint8_t *, size_t, uint64_t)
DECLARE(power);
DECLARE(pivot);

static void check(Map map, Reference reference, Map scalar)
{
    static const double values[] = {2, -1.5, 0.0001, 0.1, -4, 1, -0.0};
    const size_t count = sizeof(values) / sizeof(*values);
    uint8_t input[sizeof(values)+2], expected[sizeof(values)+2], output[sizeof(values)+2];
    double aligned[sizeof(values)/sizeof(*values)];
    memcpy(input+1, values, sizeof(values));
    for (int test = 0; test < 3; test++) {
        size_t src = test == 1 ? 15 : sizeof(values), dst = test == 2 ? 15 : sizeof(values);
        memset(expected, 0x7b, sizeof expected);
        memset(output, 0x7b, sizeof output);
        feclearexcept(FE_ALL_EXCEPT);
        errno = 0;
        if (!test) {
            reference(aligned, values, count);
            memcpy(expected+1, aligned, sizeof(aligned));
        } else {
            assert(!scalar(input+1, src, expected+1, dst, count));
            if (test == 1) assert(!(fetestexcept(FE_ALL_EXCEPT) & FE_INVALID));
        }
        int flags = fetestexcept(FE_ALL_EXCEPT), error = errno;
        feclearexcept(FE_ALL_EXCEPT);
        errno = 0;
        bool ok = map(input+1, src, output+1, dst, count);
        int actual_error = errno, actual_flags = fetestexcept(FE_ALL_EXCEPT);
        assert(ok == !test && !memcmp(output, expected, sizeof output));
        if (flags != actual_flags || error != actual_error) {
            fprintf(stderr, "case %d rounding %d expected flags %x errno %d, got %x and %d\n",
                    test, fegetround(), flags, error, actual_flags, actual_error);
            assert(0);
        }
    }
}

int main(void)
{
    const uint16_t one = 1;
    const bool little = *(const uint8_t *)&one;
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned i=0; i<sizeof(modes)/sizeof(*modes); i++) {
        assert(!fesetround(modes[i]));
        check(little ? vive_power_le : vive_power_be, reference_power, little ? vive_scalar_power_le : vive_scalar_power_be);
        check(little ? vive_pivot_le : vive_pivot_be, reference_pivot, little ? vive_scalar_pivot_le : vive_scalar_pivot_be);
    }
    assert(!fesetround(FE_TONEAREST));
    puts("native libm maps, unaligned bytes and partial scalar exits match in four rounding modes");
}
