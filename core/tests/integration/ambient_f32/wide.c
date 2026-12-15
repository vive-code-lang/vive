/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "ieee.h"
#include <assert.h>
#include <fenv.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON
#pragma STDC FP_CONTRACT DEFAULT

extern bool vive_evaluate64(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static double f64(uint64_t bits) { double x; memcpy(&x, &bits, sizeof(x)); return x; }
static float f32(uint32_t bits) { float x; memcpy(&x, &bits, sizeof(x)); return x; }
static uint64_t raw64(double x) { uint64_t bits; memcpy(&bits, &x, sizeof(x)); return bits; }
static uint32_t raw32(float x) { uint32_t bits; memcpy(&bits, &x, sizeof(x)); return bits; }

static bool reference(unsigned op, uint64_t bits, double b, double c, double d, uint64_t *out) {
    double a = f64(bits), r;
    switch (op) {
    case 0:
        if ((int64_t)bits != (int32_t)bits) return false;
        r = (int32_t)bits; break;
    case 1:
        if (bits > UINT32_MAX) return false;
        r = (uint32_t)bits; break;
    case 2: r = (int64_t)bits; break;
    case 3: r = bits; break;
    case 4:
        if (bits > UINT32_MAX) return false;
        r = f32(bits); break;
    case 5: *out = raw32((float)a); return true;
    case 6: r = a + b; break;
    case 7: r = a - b; break;
    case 8: r = a * b; break;
    case 9: r = a / b; break;
    case 10: r = fma(a,b,c); break;
    case 11: r = a*b + c*d; break;
    case 12: r = a - b*(c + -d); break;
    case 13: r = sqrt(a); break;
    case 14: r = rint(a); break;
    case 15: *out = a <= b; return true;
    case 18: r = a + a; break;
    case 21: *out = (uint64_t)lrint(a); return true;
    case 22: *out = (uint64_t)llrint(a); return true;
    case 23:
    case 24:
        if (bits > UINT32_MAX) return false;
        *out = op == 23 ? (uint64_t)lrintf(f32(bits)) : (uint64_t)llrintf(f32(bits));
        return true;
    case 19:
    case 25:
        if (((bits >> 52) & 2047) == 2047 || !(a > -1 && a < (op == 19 ? 0x1p64 : 0x1p32))) return false;
        *out = op == 19 ? (uint64_t)a : (uint32_t)a;
        return true;
    case 20:
    case 26: {
        if (bits > UINT32_MAX || ((bits >> 23) & 255) == 255) return false;
        float value = f32(bits);
        if (!(value > -1 && value < (op == 20 ? 0x1p64f : 0x1p32f))) return false;
        *out = op == 20 ? (uint64_t)value : (uint32_t)value;
        return true;
    }
    default:
        /* isfinite/sign/range decisions must leave sticky flags intact even
           for signaling NaNs that will refuse before a native conversion. */
        if ((bits >> 52 & 2047) == 2047) return false;
        if (op == 16) {
            if (!(a > -2147483649.0 && a < 2147483648.0)) return false;
            *out = (int32_t)a;
        } else {
            if (!(a >= -0x1p63 && a < 0x1p63)) return false;
            *out = (int64_t)a;
        }
        return true;
    }
    *out = raw64(r);
    return true;
}

/* Native comparisons may signal on quiet NaNs. The chosen operand keeps
   its original representation, including a signaling NaN payload. */
static void check_first(unsigned op, uint64_t sign, uint64_t inf, uint64_t quiet) {
    const uint64_t cases[] = {0, sign, inf, inf | sign, inf | quiet | 7, inf | 3};
    const int order[] = {0, 0, 1, -1};
    for (unsigned min=0; min<2; ++min)
        for (unsigned i=0; i<6; ++i)
            for (unsigned j=0; j<6; ++j) {
                bool second = i<4 && j<4 && (min ? order[j]<order[i] : order[i]<order[j]);
                uint64_t result;
                assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                assert(feraiseexcept(FE_DIVBYZERO) == 0);
                assert(vive_evaluate64(op+min,cases[i],cases[j],0,0,&result));
                assert(result == cases[second ? j : i]);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                assert((flags & ~FE_INVALID) == FE_DIVBYZERO);
                if (i == 5 || j == 5) assert(flags & FE_INVALID);
                if (i<4 && j<4) assert(!(flags & FE_INVALID));
            }
}

void check_wide(void) {
    check_first(27,UINT64_C(1)<<63,UINT64_C(0x7ff0000000000000),UINT64_C(1)<<51);
    check_first(29,1u<<31,0x7f800000,1u<<22);
    check_first(38,UINT64_C(1)<<63,UINT64_C(0x7ff0000000000000),UINT64_C(1)<<51);
    check_first(40,1u<<31,0x7f800000,1u<<22);
    const uint64_t cases[] = {
        0, 1, UINT64_MAX, UINT32_MAX, 0x80000000, 0x3f800001,
        UINT64_C(0xffffffff80000000), UINT64_C(0x8000000000000000),
        UINT64_C(0x7ff0000000000000), UINT64_C(0x7ff8000000001234),
        UINT64_C(0x7ff0000000001234), raw64(-0x1p63), raw64(0x1p63),
        raw64(-2147483648.75), raw64(-2147483649.0), raw64(2147483647.75),
        raw64(2147483648.0), raw64(0x1.fffffffffffffp31), raw64(0x1p32), raw64(0x1.fffffffffffffp63), raw64(0x1p64),
        raw64(-0x1.fffffffffffffp-1), raw64(-1.0),
        raw32(-0.5f), raw32(-1.0f), raw32(0x1p31f), raw32(0x1.fffffep31f), raw32(0x1p32f), raw32(0x1.fffffep63f), raw32(0x1p64f),
        UINT32_C(0x7f800001), raw64(1.0 + 0x1p-24), raw64(1.0 + 0x1p-52), raw64(-2.5),
    };
    const double partners[][3] = {
        {0.0, 1.0, -0.0}, {-0.0, 0.0, -0.0}, {2.0, -3.0, 0.5},
        {1.0-0x1p-52, -1.0, 1.0}, {0x1p-1022, 0x1p-54, -1.0},
    };
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    for (unsigned m=0; m<sizeof(modes)/sizeof(*modes); ++m) {
        assert(fesetround(modes[m]) == 0);
        /* Entries 34..37 use the typed spellings of conversions 2..5. */
        for (unsigned code=0; code<38; ++code) {
            if (code >= 27 && code < 34) continue;
            const unsigned op = code % 32;
            for (size_t i=0; i<sizeof(cases)/sizeof(*cases); ++i)
                for (size_t j=0; j<sizeof(partners)/sizeof(*partners); ++j) {
                    double b=partners[j][0], c=partners[j][1], d=partners[j][2];
                    uint64_t want=0xaba, got=want;
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    assert(feraiseexcept(FE_DIVBYZERO) == 0);
                    errno=E2BIG;
                    bool expected=reference(op,cases[i],b,c,d,&want);
                    int want_errno=errno;
                    int flags=fetestexcept(FE_ALL_EXCEPT);
                    assert(feclearexcept(FE_ALL_EXCEPT) == 0);
                    assert(feraiseexcept(FE_DIVBYZERO) == 0);
                    errno=E2BIG;
                    assert(vive_evaluate64(code,cases[i],raw64(b),raw64(c),raw64(d),&got) == expected);
                    int actual_errno = errno, actual_flags = fetestexcept(FE_ALL_EXCEPT);
                    if (got != want || fegetround() != modes[m] || actual_flags != flags ||
                        (op >= 21 && actual_errno != want_errno)) {
                        fprintf(stderr, "mode=%d op=%u input=%016" PRIx64
                                " actual=%016" PRIx64 "/%x/%d expected=%016" PRIx64 "/%x/%d\n",
                                modes[m], code, cases[i], got, actual_flags, actual_errno, want, flags, want_errno);
                        abort();
                    }
                }
        }
    }
}

extern bool vive_row_cell_cast(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
extern bool vive_row_cost(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
typedef bool integer_row(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

extern bool vive_row_discarded(const uint8_t *, size_t, uint64_t);
extern bool vive_row_quotient_shifted(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
extern bool vive_row_signed_shifted(uint8_t *, size_t, uint64_t, uint64_t);
extern integer_row vive_row_wide_cast;
extern integer_row vive_row_digit_pair, vive_row_trial, vive_row_signed_quotient, vive_row_signed_cast, vive_row_mixed_cast;
extern integer_row vive_row_word_cast;
extern integer_row vive_row_filtered, vive_row_choice, vive_row_quotient, vive_row_integer, vive_row_i32, vive_row_u32;

enum { LANES = 33 };
typedef uint8_t lane[8];
static void encode(lane dst, uint64_t bits) {
    for (unsigned j=0; j<8; ++j) dst[j] = bits >> (8*j);
}

/* Compare every published byte and the floating status with the committed
   scalar prefix, including operations before a refusing store. */
static int compare_row(integer_row *op, lane *a, lane *b, size_t inputs, size_t outputs, size_t end) {
    lane expected[LANES], dst[LANES];
    memset(expected, 42, sizeof(expected));
    memset(dst, 42, sizeof(dst));
    fenv_t original, start;
    feholdexcept(&original);
    feraiseexcept(FE_UNDERFLOW);
    fegetenv(&start);
    for (size_t i=0; i<inputs && i<=end; ++i) {
        bool ok = op ? op(a[i],8,b[i],8,expected[i],8,1)
                    : vive_row_cost(a[i],8,expected[i],i<outputs ? 8 : 0,1);
        assert(ok == (i<end));
    }
    vv_ieee_status status = vv_ieee_status_read();
    int flags = fetestexcept(FE_ALL_EXCEPT), rounding = fegetround();
    fesetenv(&start);
    errno = E2BIG;
    bool ok = op ? op(*a,8*inputs,*b,8*inputs,*dst,8*outputs,LANES)
                : vive_row_cost(*a,8*inputs,*dst,8*outputs,LANES);
    assert(ok == (end == LANES) && !memcmp(dst, expected, sizeof(dst)));
    assert(errno == E2BIG && vv_ieee_status_read() == status);
    assert(fegetround() == rounding && fetestexcept(FE_ALL_EXCEPT) == flags);
    /* The zero divisor is read before the short output refuses the last write. */
    if (!b && inputs == LANES) assert(flags & FE_DIVBYZERO);
    fesetenv(&original);
    return flags;
}

void check_cost(void) {
    lane a[LANES] = {0}, b[LANES];
    const uint8_t cells[4*LANES] = {0,0,0,0,255,255,255,255};
    encode(a[1], raw64(4294967295.0));
    memset(b, 42, sizeof(b));
    assert(vive_row_cell_cast(cells, sizeof(cells), *b, sizeof(b), LANES));
    assert(!memcmp(a,b,sizeof(a)));

    for (unsigned i=0; i<LANES; ++i) encode(a[i], UINT64_C(0x400fffffffffffff) - i);
    encode(a[17], 1);
    encode(a[20], UINT64_C(0x7ff0000000001234));
    encode(a[32], 0);
    memcpy(b,a,sizeof(a));
    assert(!vive_row_cost(*a,sizeof(a),*a,sizeof(a),LANES) && !memcmp(a,b,sizeof(a)));
    compare_row(NULL,a,NULL,33,33,33);
    compare_row(NULL,a,NULL,32,33,32);
    compare_row(NULL,a,NULL,33,32,32);

    if (vv_ieee_admitted()) {
        for (unsigned i=0; i<LANES; ++i) {
            encode(a[i], raw64(1.0));
            encode(b[i], raw64(1.0));
        }
        /* The select hides the sum. Invalid must survive if the add ran. */
        encode(b[3], UINT64_C(0x7ff0000000000001));
        assert(compare_row(vive_row_filtered,a,b,LANES,LANES,LANES) & FE_INVALID);
        assert(!(compare_row(vive_row_filtered,a,b,3,LANES,3) & FE_INVALID));
        /* Plain and normalized results can die before the caller reads the flags. */
        fenv_t saved;
        feholdexcept(&saved);
        feraiseexcept(FE_DIVBYZERO);
        assert(vive_row_discarded(*b,sizeof(b),1));
        assert(fetestexcept(FE_ALL_EXCEPT) == (FE_DIVBYZERO | FE_INVALID));
        encode(a[5], UINT64_C(0x7fefffffffffffff));
        assert(vive_row_discarded(*a,sizeof(a),0));
        assert(fetestexcept(FE_ALL_EXCEPT) == (FE_DIVBYZERO | FE_INVALID | FE_OVERFLOW | FE_INEXACT));
        /* Each odd lap replaces the even result. Only the even input signals. */
        feclearexcept(FE_INVALID);
        encode(a[2], UINT64_C(0x7ff0000000000001));
        assert(vive_row_discarded(*a,sizeof(a),2));
        assert(fetestexcept(FE_INVALID));
        fesetenv(&saved);
    }

    for (unsigned i=0; i<LANES; ++i) {
        encode(a[i], i);
        /* Only lane 3 rounds inexactly, and its choice drops both conversions. */
        encode(b[i], raw64(i == 3 ? 7.75 : 0));
    }
    compare_row(vive_row_integer,a,b,33,33,33);
    encode(a[18], (UINT64_C(1)<<63) + 1);
    encode(a[20], 0);
    encode(b[20], raw64(-0.75));
    compare_row(vive_row_integer,a,b,33,33,33);
    encode(a[18], 18);
    const uint64_t bad[] = {raw64(-1),raw64(0x1p64),raw64(0x1.0000000000001p64),UINT64_C(0x7ff8000000001234)};
    encode(b[21], UINT64_C(0x7ff0000000000001)); /* Unvisited signaling NaN. */
    for (unsigned k=0; k<sizeof(bad)/sizeof(*bad); ++k) {
        encode(b[20], bad[k]);
        compare_row(vive_row_integer,a,b,33,33,20);
    }

    /* The cases above refuse the first conversion. Here only the second refuses. */
    encode(b[17], raw64(0x1p31));
    assert(!(compare_row(vive_row_integer,a,b,33,33,17) & FE_INVALID));

    for (unsigned i=0; i<LANES; ++i) {
        encode(a[i], i);
        encode(b[i], 3);
    }
    encode(a[29], UINT64_MAX);
    encode(a[30], (UINT64_C(1) << 63) + 1024);
    encode(a[31], (UINT64_C(1) << 63) + 1025);
    compare_row(vive_row_word_cast,a,b,LANES,LANES,LANES);
    encode(a[4], UINT64_C(1) << 53);
    encode(a[8], (UINT64_C(1) << 53) + 1);
    encode(b[6], UINT64_C(1) << 60);
    encode(b[7], 0xfffff);
    encode(b[8], 0x100000);
    compare_row(vive_row_quotient,a,b,33,33,33);
    compare_row(vive_row_trial,a,b,33,33,33);
    compare_row(vive_row_digit_pair,a,b,33,33,33);
    encode(b[6], 3);
    encode(a[8], 8); /* The first group can commit. */
    encode(b[17], 0); /* The next lane's 0/0 must not raise invalid. */
    encode(a[18], 0);
    encode(b[18], 0);
    compare_row(vive_row_trial,a,b,33,33,17);
    compare_row(vive_row_digit_pair,a,b,33,33,17);
    int flags = compare_row(vive_row_quotient,a,b,33,33,17);
    assert((flags & (FE_DIVBYZERO | FE_INVALID)) == FE_DIVBYZERO);

    /* The first quotient replaces the divisor of lane 8 with zero. */
    for (unsigned i=0; i<LANES; ++i) {
        encode(a[i], i == 9 ? 0 : 1);
        encode(b[i], 2);
    }
    lane expected[LANES];
    memcpy(expected,b,sizeof(b));
    memset(expected[8],0,8*sizeof(lane));
    fenv_t saved;
    feholdexcept(&saved);
    assert(!vive_row_quotient_shifted(*a,sizeof(a),*b,sizeof(b),8*sizeof(lane),LANES-8));
    assert(!memcmp(b,expected,sizeof(b)));
    assert(fetestexcept(FE_DIVBYZERO | FE_INVALID) == FE_DIVBYZERO);
    fesetenv(&saved);

    /* Include INT32_MIN / -1 and negative fractional quotients. */
    for (unsigned i=0; i<LANES; ++i) {
        encode(a[i], UINT64_C(0x80000000) + i);
        encode(b[i], i % 2 ? 3 : UINT32_MAX);
    }
    compare_row(vive_row_wide_cast,a,b,LANES,LANES,LANES);
    compare_row(vive_row_wide_cast,a,b,17,LANES,17);
    compare_row(vive_row_signed_quotient,a,b,LANES,LANES,LANES);
    encode(b[17], 0);
    encode(a[18], 0);
    encode(b[18], 0);
    flags = compare_row(vive_row_signed_quotient,a,b,LANES,LANES,17);
    assert((flags & (FE_DIVBYZERO | FE_INVALID)) == FE_DIVBYZERO);

    for (unsigned i=0; i<LANES; ++i) encode(a[i], raw64(i % 2 ? -0x1p63 : -0.75));
    compare_row(vive_row_signed_cast,a,b,LANES,LANES,LANES);
    encode(a[18], UINT64_C(0x7ff0000000000001));
    encode(a[17], raw64(0x1p63));
    compare_row(vive_row_signed_cast,a,b,LANES,LANES,17);
    encode(a[17], raw64(-0x1p63) + 1);
    compare_row(vive_row_signed_cast,a,b,LANES,LANES,17);

    /* Each zero replaces the next input before its conversion can refuse. */
    encode(a[0],0);
    memset(expected,0,sizeof(expected));
    assert(vive_row_signed_shifted(*a,sizeof(a),8,LANES-1));
    assert(!memcmp(a,expected,sizeof(a)));

    /* A second conversion refuses. Only earlier conversions may set inexact. */
    for (unsigned i=0; i<LANES; ++i) encode(a[i], raw64(1.0));
    /* Unsigned conversion can observe the smallest subnormal in FP status. */
    encode(a[0], 1);
    compare_row(vive_row_mixed_cast,a,b,LANES,LANES,LANES);
    encode(a[0], raw64(1.0));
    encode(a[17], raw64(-2.0));
    encode(a[18], raw64(0.25));
    compare_row(vive_row_mixed_cast,a,b,LANES,LANES,17);
    encode(a[17], raw64(-2.5));
    compare_row(vive_row_mixed_cast,a,b,LANES,LANES,17);

    for (int sign=0; sign<=1; ++sign) {
        integer_row *op = sign ? vive_row_i32 : vive_row_u32;
        int64_t lower = sign ? INT32_MIN : 0;
        int64_t upper = sign ? INT32_MAX : UINT32_MAX;
        for (unsigned i=0; i<LANES; ++i) {
            encode(a[i], i&1 ? lower : upper);
            encode(b[i], raw64(i&1 ? (double)lower : (double)upper));
        }
        compare_row(op,a,b,33,33,33);
        encode(b[18], raw64((double)lower - 0.75));
        compare_row(op,a,b,33,33,33);
        encode(b[18], UINT64_C(0x7ff0000000000001));
        compare_row(op,a,b,33,33,18);
        encode(a[17], upper+1);
        compare_row(op,a,b,33,33,17);
    }

    for (unsigned i=0; i<LANES; ++i) {
        encode(a[i], i%3);
        encode(b[i], raw64(i%3 == 0 ? 0.5 : 2));
    }
    encode(b[18], UINT64_C(0x7ff0000000000001)); /* Neither operation executes. */
    encode(b[2], 0); /* Untaken division by zero. */
    compare_row(vive_row_choice,a,b,33,33,33);
    encode(b[17], (uint64_t)raw32(0x1p31f) << 32); /* Taken, refusing cast. */
    encode(b[19], 0); /* The later divide must not affect status. */
    compare_row(vive_row_choice,a,b,33,33,17);
}
