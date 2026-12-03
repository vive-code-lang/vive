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
    assert(!vive_double_sum(0, 0, &out) && out == 0x3f800000);
    assert(fegetround() == FE_TOWARDZERO);
    assert(fesetround(FE_TONEAREST) == 0);
#ifdef __x86_64__
    _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_ON);
    assert(vive_sum(0x00800001, 0x80800000, &out) && out == 0);
    assert(!vive_double_sum(0x3f800000, 0, &out) && out == 0);
    assert(_MM_GET_FLUSH_ZERO_MODE() == _MM_FLUSH_ZERO_ON);
#endif
}
