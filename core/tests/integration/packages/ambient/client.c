/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <string.h>
#include "rounding.h"
#ifdef __x86_64__
#include <xmmintrin.h>
#endif

typedef bool (*products_fn)(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

static void product_rows(void) {
    /* Partial writes, negative zero, small product, cancellation after
       a rounded product, invalid product and NaN publication. */
    const uint32_t start[] = {0x3f800000, 0x80000000, 0, 0xbf800000, 0, 0xffe5ffff};
    const uint32_t x[] = {0x3f800000, 0x80003456, 0x00800000, 0x3f800001, 1, 0};
    const uint32_t y[] = {0x3f800000, 0x3f800000, 0x3f000000, 0x3f7ffffe, 0x7f800000, 0};
    const uint32_t nearest[] = {0x40000000, 0x80000000, 0, 0, 0x7fc00000, 0x7fc00000};
    products_fn f[] = {vive_scalar_products, vive_flushed_products};
    int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned m = 0; m < 4; ++m) {
        for (size_t n = 0; n <= sizeof y; n += 4) {
            uint32_t result[2][6];
            int flags[2];
            for (unsigned side = 0; side < 2; ++side) {
                memcpy(result[side], start, sizeof start);
                assert(fesetround(modes[m]) == 0);
                assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                assert(feraiseexcept(FE_DIVBYZERO) == 0);
                assert(f[side]((uint8_t *)result[side], sizeof start,
                                (const uint8_t *)x, sizeof x, (const uint8_t *)y, n) == (n == sizeof y));
                flags[side] = fetestexcept(FE_ALL_EXCEPT);
                assert(fegetround() == modes[m]);
            }
            assert(flags[0] == flags[1]);
            assert(memcmp(result[0], result[1], sizeof start) == 0);
            if (m == 0) assert(memcmp(result[1], nearest, n) == 0);
        }
    }
    assert(fesetround(FE_TONEAREST) == 0);
}

static void pair_sums(void) {
    /* Subnormal input, cancellation into a subnormal, and a signalling NaN. */
    const uint32_t src[] = {1, 0x80000000, 0x00800000, 0x80800001, 0x7f800001, 0};
    uint32_t want[3], got[3];
    const uint8_t *input = (const uint8_t *)src;
    assert(vive_scalar_sums((uint8_t *)want, sizeof want, input, sizeof src));
    assert(vive_pair_sums((uint8_t *)got, sizeof got, input, sizeof src));
    assert(memcmp(got, want, sizeof want) == 0);
}

int main(void) {
    pair_sums();
    product_rows();
    uint32_t out;
    /* 1 + 3/4 ulp rounds up to nearest but down towards zero. */
    assert(vive_double_sum(0x3f800000, 0x33c00000, &out) && out == 0x40000001);
    assert(fesetround(FE_TOWARDZERO) == 0);
    assert(vive_sum(0x3f800000, 0x33c00000, &out) && out == 0x3f800000);
    assert(vive_family_sum(0x3f800000, 0x33c00000, &out) && out == 0x3f800000);
    assert(!vive_double_sum(0, 0, &out) && out == 0x3f800000);
    /* Both conversions inherit the caller's rounding mode. */
    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
    assert(vive_samples(16777219, 2, &out) && out == 0x4c000001);
    assert(fetestexcept(FE_INEXACT));
    uint32_t positive;
    assert(vive_convert_samples(-16777219, UINT32_MAX, &out, &positive));
    assert(out == 0xcb800001 && positive == 0x4f7fffff);
    /* Static arithmetic rounds each step at its declared precision. */
    uint64_t narrow, wide, tiny, invalid;
    assert(feclearexcept(FE_ALL_EXCEPT) == 0 && feraiseexcept(FE_DIVBYZERO) == 0);
    assert(vive_constants(&narrow, &wide, &tiny, &invalid));
    assert(narrow == 0 && wide == UINT64_C(0x3ff0000000000000));
    assert(tiny == UINT64_C(0x8000000000000000) && invalid == UINT64_C(0x7ff8000000000000));
    assert(fetestexcept(FE_ALL_EXCEPT) == FE_DIVBYZERO);
    assert(fegetround() == FE_TOWARDZERO);
    assert(fesetround(FE_TONEAREST) == 0);
#ifdef __x86_64__
    _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_ON);
    assert(vive_sum(0x00800001, 0x80800000, &out) && out == 0);
    assert(!vive_double_sum(0x3f800000, 0, &out) && out == 0);
    assert(_MM_GET_FLUSH_ZERO_MODE() == _MM_FLUSH_ZERO_ON);
#endif
}
