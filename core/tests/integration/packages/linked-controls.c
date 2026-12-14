/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include "controls.h"

static int first, second;

static bool note(const void *self, uint64_t step) {
    (void)self;
    if (step == 0) first = fegetround();
    else second = fegetround();
    assert(fesetround(FE_UPWARD) == 0);
    assert(feraiseexcept(FE_DIVBYZERO) == 0);
    return step != 2;
}

int main(void) {
    const vv_table_vv_obj_Observer table = {note};
    const vv_obj_Observer io = {0, &table};
    const uint64_t one = UINT64_C(0x3ff0000000000000);
    const uint64_t half_ulp = UINT64_C(0x3ca0000000000000);
    uint64_t sum = 0;
    assert(fesetround(FE_TONEAREST) == 0);
    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
    assert(vive_strict_sum(&io, 1, one, half_ulp, &sum) && sum == one);
    assert(second == FE_TONEAREST && fegetround() == FE_TONEAREST);
    assert(fetestexcept(FE_DIVBYZERO));
    assert(!vive_strict_sum(&io, 2, one, one, &sum) && sum == one);
    assert(second == FE_TONEAREST && fegetround() == FE_TONEAREST);

    /* A caller without ordinary arithmetic can observe the host's changes. */
    assert(vive_report(&io, 1) && second == FE_UPWARD);
    assert(fesetround(FE_DOWNWARD) == 0);
    assert(vive_report(&io, 1) && first == FE_DOWNWARD && second == FE_UPWARD);
}
