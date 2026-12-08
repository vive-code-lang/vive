/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

static double value(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static uint64_t bits(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static float single(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static bool is_qnan(uint64_t u) {
    return (u & UINT64_C(0x7ff8000000000000)) == UINT64_C(0x7ff8000000000000);
}

#ifdef REFERENCE
/* Independent C functions with the same native floating ABI and driver options. */
static __attribute__((noinline)) double recurrence(double x, double y) {
    return (0.02*x-y)/1.02;
}
static __attribute__((noinline)) double add_magnitude(double x, double y) {
    return x + (y >= 0.0 ? y : -y);
}
static __attribute__((noinline)) double count_value(uint64_t n) { return (double)n; }
static __attribute__((noinline)) double mixed(int64_t n, float x) { return (double)n + (double)x; }
uint64_t native_reference(unsigned which, uint64_t a, uint64_t b) {
    if (which==5) return bits(count_value(a));
    if (which==6) return bits(mixed((int64_t)a,single((uint32_t)b)));
    double x = value(a), y = value(b);
    return bits(which ? add_magnitude(x,y) : recurrence(x,y));
}
#elif defined(STRICT_REFERENCE)
#pragma STDC FENV_ACCESS ON
/* Evaluate between the caller's clear/read of the hardware exception flags.
   Some compilers may move a known comparison across fenv calls in the same
   function even when the translation unit uses -frounding-math. */
uint64_t strict_reference(unsigned which, uint64_t a, uint64_t b) {
    double x=value(a), y=value(b);
    if (which==2 || which==8) {
        if (which==8) x=x>=0.0 ? x+y : x/y;
        return bits(x>=0.0 ? x+y : x/y);
    }
    if (which==3) return bits(sqrt(x<0.0 ? 1.0 : x)+y);
    if (which==7) return bits((double)(int32_t)a + (double)(uint32_t)b);
    return bits(hypot(x,y));
}
#else
#pragma STDC FENV_ACCESS ON
extern uint64_t native_reference(unsigned, uint64_t, uint64_t);
extern uint64_t strict_reference(unsigned, uint64_t, uint64_t);
extern bool vive_policy(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_strict_sum(uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t sum;
    assert(fesetround(FE_UPWARD) == 0);
    assert(vive_policy(9, bits(1.0), bits(0x1p-53), &sum) && sum == bits(0x1.0000000000001p0));
    assert(!vive_strict_sum(bits(1.0), bits(0x1p-53), &sum));
    assert(fesetround(FE_TONEAREST) == 0);
    assert(vive_strict_sum(bits(1.0), bits(0x1p-53), &sum) && sum == bits(1.0));

    const uint64_t samples[] = {0, UINT64_C(1)<<63, 1, bits(1.0), bits(-1.0),
        bits(0x1p-53), bits(0x1p1022), UINT64_C(0xfff8000000000045), UINT32_MAX,
        UINT64_C(0xffffffff80000000), (UINT64_C(1)<<53)+1, UINT64_C(0x3f000000)};
    const int modes[] = {FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for (unsigned m=0; m<4; ++m) {
        assert(fesetround(modes[m]) == 0);
        for (unsigned k=0; k<9; ++k)
            for (unsigned i=0; i<sizeof(samples)/sizeof(*samples); ++i)
                for (unsigned j=0; j<sizeof(samples)/sizeof(*samples); ++j) {
                    uint64_t a=samples[i], b=samples[j], got=0;
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    bool strict = (k>=2 && k<=4) || k>=7;
                    bool valid = k!=7 || ((int64_t)a==(int32_t)a && b<=UINT32_MAX);
                    uint64_t want=!valid ? got : strict ? strict_reference(k,a,b) : native_reference(k,a,b);
                    int flags=fetestexcept(FE_ALL_EXCEPT);
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    bool ok = vive_policy(k,a,b,&got);
                    /* Either input may supply the quiet NaN when both are NaN. */
                    bool competing = is_qnan(a) && is_qnan(b) && is_qnan(got) && is_qnan(want);
                    if (ok != valid || (got != want && !competing)) {
                        fprintf(stderr, "op=%u mode=%d a=%016" PRIx64 " b=%016" PRIx64
                                " got=%016" PRIx64 " expected=%016" PRIx64 "\n", k,modes[m],a,b,got,want);
                        return 1;
                    }
                    assert(fegetround()==modes[m]);
                    int raised = fetestexcept(FE_ALL_EXCEPT);
                    if (strict && raised != flags) {
                        fprintf(stderr, "op=%u mode=%d a=%016" PRIx64 " b=%016" PRIx64
                                " exceptions=%x expected=%x\n", k,modes[m],a,b,raised,flags);
                        return 1;
                    }
                }
    }
}
#endif
