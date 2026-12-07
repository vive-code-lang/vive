/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include "rounding.h"
#ifdef __x86_64__
#include <xmmintrin.h>
#endif

int main(void) {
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
