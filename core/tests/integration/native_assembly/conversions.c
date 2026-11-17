/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>

extern bool vive_convert(uint64_t, uint64_t, uint64_t, uint64_t *);

static void expect(unsigned width, unsigned op, uint64_t bits, int64_t value, int raised)
{
    const uint64_t sentinel = UINT64_C(0xade1cafeed);
    uint64_t out = sentinel;
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    bool ok = vive_convert(width, op, bits, &out);
#if defined(VIVE_DISABLE_ASM) || (!defined(__aarch64__) && !defined(__x86_64__))
    bool portable = true;
#elif defined(__x86_64__)
    bool portable = op == 3 && !__builtin_cpu_supports("sse4.1");
#else
    bool portable = false;
#endif
    if (portable) {
        if (raised == FE_INVALID) {
            assert(!ok && out == sentinel);
            return;
        }
        raised = -1; /* The checked fallback follows the host's elementary operations. */
    }
    assert(ok && out == (uint64_t)value);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    assert(raised < 0 ? (flags & FE_DIVBYZERO) != 0 : flags == (raised | FE_DIVBYZERO));
}

int main(void)
{
    const uint64_t minus_1_5[] = {UINT32_C(0xbfc00000), UINT64_C(0xbff8000000000000)};
    const uint64_t inf[] = {UINT32_C(0x7f800000), UINT64_C(0x7ff0000000000000)};
    const uint64_t nan[] = {UINT32_C(0x7fc00001), UINT64_C(0x7ff8000000000001)};
    const uint64_t limit[] = {UINT32_C(0x5f000000), UINT64_C(0x43e0000000000000)};
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const int64_t rounded[] = {-2, -2, -1, -1};
#if defined(__aarch64__)
    const int64_t invalid_nan = 0, overflow32 = INT32_MAX, overflow64 = INT64_MAX;
    const int floor_flags = FE_INEXACT;
#else
    const int64_t invalid_nan = INT64_MIN, overflow32 = INT32_MIN, overflow64 = INT64_MIN;
    const int floor_flags = 0;
#endif
    for (int j = 0; j < 4; ++j) {
        assert(!fesetround(modes[j]));
        for (int i = 0; i < 2; ++i) {
            unsigned width = i ? 64 : 32;
            expect(width, 0, minus_1_5[i], -1, FE_INEXACT);
            expect(width, 1, minus_1_5[i], -1, FE_INEXACT);
            expect(width, 2, minus_1_5[i], rounded[j], FE_INEXACT);
            expect(width, 0, inf[i], overflow32, FE_INVALID);
            expect(width, 1, limit[i], overflow64, FE_INVALID);
            expect(width, 2, nan[i], invalid_nan, FE_INVALID);
        }
        expect(64, 3, minus_1_5[1], -2, floor_flags);
        expect(64, 3, limit[1], overflow64, FE_INVALID);
        assert(fegetround() == modes[j]);
    }
    return 0;
}
