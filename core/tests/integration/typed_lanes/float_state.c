/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <fenv.h>
#include <math.h>
#include <string.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#pragma STDC FENV_ACCESS ON

extern bool vive_test_converted_rows(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);

extern bool vive_test_finite_words(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

extern bool vive_test_lookup_pair(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool lookup_pair_flags(void) {
    /* Zero divided by itself is invalid. The square of 2^64 overflows. */
    const uint8_t table[] = {0, 0, 0, 0, 0, 0, 128, 95};
    const uint8_t codes[32] = {0, 1};
    uint8_t dst[sizeof(codes) * 4];
    fenv_t saved;
    feholdexcept(&saved);
    bool kept = true;
    for (uint64_t square_only = 0; square_only <= 1; ++square_only) {
        feclearexcept(FE_ALL_EXCEPT);
        bool ok = vive_test_lookup_pair(codes, sizeof(codes), table, sizeof(table),
                                        dst, sizeof(dst), square_only);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        kept = kept && ok && flags == (FE_INVALID | FE_OVERFLOW | FE_INEXACT);
    }
    fesetenv(&saved);
    return kept;
}

bool converted_row_flags(void) {
    const uint8_t keys[11] = {0};
    fenv_t saved;
    feholdexcept(&saved);
    bool matches = true;
    /* The only inexact word sits on either side of the third row's short key. */
    for (unsigned row = 1; row <= 2; ++row) {
        uint8_t dst[192] = {0};
        const uint8_t big[4] = {1, 0, 0, 1};
        memcpy(dst + row * 64, big, 4);
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        bool ok = vive_test_converted_rows(keys, sizeof(keys), dst, sizeof(dst), 3, 16, 64);
        int expected = FE_DIVBYZERO | (row == 1 ? FE_INEXACT : 0);
        matches = matches && !ok && fetestexcept(FE_ALL_EXCEPT) == expected;
    }
    /* All results are constant. Rounding just the middle input still sets inexact. */
    uint8_t src[17 * 4] = {0}, out[17];
    memset(src + 8 * 4, 0xff, 4);
    feclearexcept(FE_ALL_EXCEPT);
    matches = matches && vive_test_finite_words(src, sizeof(src), out, sizeof(out), 17)
                      && fetestexcept(FE_ALL_EXCEPT) == FE_INEXACT;
    fesetenv(&saved);
    return matches;
}

extern bool vive_test_sample_map(const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t);

bool refusal_preserves_fp_state(void) {
    uint8_t src[32] = {3, 0, 1}, dst[32] = {0};
    fenv_t saved;
    const int saved_errno = errno;
    feholdexcept(&saved);
    errno = 79;
    /* The second byte refuses before its sqrt(-2). The third would run sqrt(-1). */
    bool ok = vive_test_sample_map(src, sizeof(src), dst, sizeof(dst), 32, 0, UINT32_C(0xc0000000));
    bool preserved = !ok && errno == 79 && !(fetestexcept(FE_INVALID));
    fesetenv(&saved);
    errno = saved_errno;
    return preserved;
}

extern bool vive_test_exponent_map(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);

extern bool vive_test_signed_root(int64_t, uint32_t *);

bool committed_domain_matches_libm(void) {
    uint8_t src[65], dst[65];
    memset(src, 3, sizeof(src));
    src[3] = src[47] = 0;
    fenv_t saved;
    const int saved_errno = errno;
    feholdexcept(&saved);
    volatile float negative = -2.0f;
    errno = 79;
    volatile float domain = sqrtf(negative);
    (void)domain;
    const int expected_errno = errno;
    const int expected_invalid = fetestexcept(FE_INVALID);
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_OVERFLOW);
    errno = 79;
    bool ok = vive_test_exponent_map(src, sizeof(src), dst, sizeof(dst), 0, UINT32_C(0xc0000000));
    bool matches = ok && errno == expected_errno && fetestexcept(FE_INVALID) == expected_invalid
                   && fetestexcept(FE_OVERFLOW);
    for (size_t i = 0; i < sizeof(src); ++i)
        matches = matches && dst[i] == (src[i] ? 127 : 255);
    feclearexcept(FE_INVALID);
    errno = 79;
    uint32_t bits;
    ok = vive_test_signed_root(-2, &bits);
    matches = matches && ok && (bits & 0x7fc00000) == 0x7fc00000
              && errno == expected_errno && fetestexcept(FE_INVALID) == expected_invalid;
    fesetenv(&saved);
    errno = saved_errno;
    return matches;
}

extern bool vive_test_carried_fenv(const uint8_t *, size_t, uint8_t *, size_t);

bool carried_sqrt_sets_invalid(void) {
    const size_t lengths[] = {1, 4, 8, 16};
    uint8_t src[16], dst[16];
    memset(src, 1, sizeof(src));
    fenv_t saved;
    const int saved_errno = errno;
    feholdexcept(&saved);
    bool matches = true;
    for (size_t i = 0; i < sizeof(lengths)/sizeof(lengths[0]); ++i) {
        size_t n = lengths[i];
        feclearexcept(FE_ALL_EXCEPT);
        bool ok = vive_test_carried_fenv(src, n, dst, n);
        matches = matches && ok && (fetestexcept(FE_INVALID) != 0) == (n > 1);
    }
    fesetenv(&saved);
    errno = saved_errno;
    return matches;
}

extern bool vive_test_magnitude(uint8_t *, size_t, uint64_t);

bool domain_root_flags(void) {
    fenv_t saved;
    const int saved_errno = errno;
    feholdexcept(&saved);
    feraiseexcept(FE_DIVBYZERO);
    errno = 79;
    uint8_t result[8];
    bool ok = vive_test_magnitude(result, 8, UINT64_C(0xbff0000000000000));
    bool matches = ok && errno == 79 && fetestexcept(FE_ALL_EXCEPT) == (FE_INEXACT | FE_DIVBYZERO);
    fesetenv(&saved);
    errno = saved_errno;
    return matches;
}

extern bool vive_test_wide_root(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool wide_root_flags(void) {
    uint8_t src[33 * 4] = {0}, dst[sizeof(src)], scalar[4];
    for (size_t i = 0; i < 33; ++i) {
        src[4*i+2] = 0x80;
        src[4*i+3] = i == 21 ? 0xbf : 0x3f;
    }
    fenv_t saved;
    const int saved_errno = errno;
    feholdexcept(&saved);
    feraiseexcept(FE_DIVBYZERO);
    errno = 79;
    bool matches = !vive_test_wide_root(src, sizeof(src), dst, 19*4, 33)
                   && errno == 79 && fetestexcept(FE_ALL_EXCEPT) == FE_DIVBYZERO;
    matches &= vive_test_wide_root(src, sizeof(src), dst, sizeof(dst), 33);
    int full_errno = errno;
    matches &= fetestexcept(FE_ALL_EXCEPT) == (FE_DIVBYZERO | FE_INVALID);
    errno = 79;
    matches &= vive_test_wide_root(src+21*4, 4, scalar, 4, 1);
    matches &= errno == full_errno && memcmp(scalar, dst+21*4, 4) == 0;
    fesetenv(&saved);
    errno = saved_errno;
    return matches;
}

extern bool vive_test_paired_taps(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool refused_tap_sets_overflow(void) {
    const uint8_t largest[] = {0xff, 0xff, 0x7f, 0x7f};
    uint8_t dst[4] = {0};
    fenv_t saved;
    feholdexcept(&saved);
    bool ok = vive_test_paired_taps(largest, 4, dst, 4, 1);
    bool raised = !ok && fetestexcept(FE_OVERFLOW);
    fesetenv(&saved);
    return raised;
}
