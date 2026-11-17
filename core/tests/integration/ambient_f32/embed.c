/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>

static __attribute__((noinline)) double before(double x, double y, double z) { return x*y+z; }
#include "checked.h"
static __attribute__((noinline)) double after(double x, double y, double z) { return x*y+z; }

int main(void) {
    /* Single rounding produces -2^-104 and two roundings produce zero. */
    volatile double x = 1.0 + 0x1p-52, y = 1.0 - 0x1p-52, z = -1.0;
    assert(before(x,y,z) == after(x,y,z));
    uint64_t zero = 1;
    assert(vive_policy(0,0,0,&zero));

    /* Transport preserves signaling NaNs and signed zero under every rounding mode. */
    volatile uint32_t singles[] = {0x80000000, 0xff800017, 0x7fc05555};
    volatile uint64_t doubles[] = {UINT64_C(0x8000000000000000), UINT64_C(0xfff0000000000017),
                                   UINT64_C(0x7ff8000000005555)};
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned i = 0; i < sizeof(modes)/sizeof(*modes); ++i) {
        assert(fesetround(modes[i]) == 0 && feclearexcept(FE_ALL_EXCEPT) == 0);
        assert(feraiseexcept(FE_DIVBYZERO) == 0);
        for (unsigned j = 0; j < sizeof(singles)/sizeof(*singles); ++j) {
            assert(vv_ieee_bits32(vv_ieee_f32(singles[j])) == singles[j]);
            assert(vv_ieee_bits64(vv_ieee_f64(doubles[j])) == doubles[j]);
        }
        assert(fegetround() == modes[i] && fetestexcept(FE_ALL_EXCEPT) == FE_DIVBYZERO);
    }
}
