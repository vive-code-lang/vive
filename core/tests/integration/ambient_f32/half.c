/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON

bool vive_half_bits(uint64_t, uint64_t, uint64_t *);
bool vive_refused_widen(uint64_t, uint64_t *);
bool vive_refused_narrow(uint32_t, uint64_t *);

#if defined(__FLT16_MANT_DIG__) && __FLT16_MANT_DIG__ == 11 && __FLT16_MAX_EXP__ == 16
static uint64_t reference(int narrow, uint32_t encoding)
{
    if (narrow) {
        float value;
        memcpy(&value, &encoding, sizeof(value));
        _Float16 half = (_Float16)value;
        uint16_t bits;
        memcpy(&bits, &half, sizeof(bits));
        return bits;
    }
    uint16_t bits = encoding;
    _Float16 half;
    memcpy(&half, &bits, sizeof(half));
    float value = (float)half;
    memcpy(&encoding, &value, sizeof(encoding));
    return encoding;
}
#endif

void check_half(void)
{
    uint64_t out = 971;
    uint64_t count;
    assert(vive_refused_widen(0x10000, &count) && count == 1);
    assert(!vive_half_bits(0, 0x10000, &out) && out == 971);
#if defined(__FLT16_MANT_DIG__) && __FLT16_MANT_DIG__ == 11 && __FLT16_MAX_EXP__ == 16
    assert(vive_refused_narrow(0, &count) && count == 0);
    const uint32_t small[] = {0, 0x8000, 1, 0x3ff, 0x400, 0x3c01, 0x7bff,
                              0x7c00, 0xfc00, 0x7d21, 0xfe19};
    const uint32_t wide[] = {0, 0x80000000, 0x33800000, 0x33000000, 0x3f801000,
                             0xbf801000, 0x477fe000, 0x47800000, 0xff810000, 0x7fc7c000};
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    fenv_t saved;
    assert(fegetenv(&saved) == 0);
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); m++) {
        assert(fesetround(modes[m]) == 0);
        for (int dir = 0; dir < 2; dir++) {
            const uint32_t *cases = dir ? wide : small;
            size_t count = dir ? sizeof(wide) / sizeof(*wide) : sizeof(small) / sizeof(*small);
            for (size_t i = 0; i < count; i++) {
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_DIVBYZERO);
                uint64_t want = reference(dir, cases[i]);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_DIVBYZERO);
                assert(vive_half_bits(dir, cases[i], &out));
                assert(out == want && fetestexcept(FE_ALL_EXCEPT) == flags);
            }
        }
    }
    assert(fesetenv(&saved) == 0);
#else
    assert(vive_refused_narrow(0, &count) && count == 1);
    assert(!vive_half_bits(0, 0, &out) && out == 971);
    assert(!vive_half_bits(1, 0, &out) && out == 971);
#endif
}
