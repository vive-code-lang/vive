/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
#include "libavcodec/celp_filters.h"

void stock_celp_lp_synthesis_filterf(float *, const float *, const float *, int, int);

enum { mixed_payloads = 19, flushed_padding };

static uint32_t draw(uint32_t *seed)
{
    return *seed = *seed * 1664525u + 1013904223u;
}

static int compare(int count, int order, int layout, int rounding, uint32_t seed)
{
    enum { arena = 2400, out = 256 };
    float stock[arena], checked[arena];
    const int sample_at[] = {1024, out, out-1, out+1, out-5, out+5, 1024, 1024,
                             1024, 1024, out-2, out+2, out+count-1};
    const int taps_at[] = {1900, 1900, 1900, 1900, 1900, 1900, out-3, out+1,
                           out+count-1, out-order, out+2, out-4, out+count+1};
    int input = sample_at[layout], taps = taps_at[layout];
    uint32_t state = seed;
    fesetround(FE_TONEAREST);
    for (int i = 0; i < arena; ++i)
        stock[i] = (int32_t)draw(&state) / 0x1p31f;
    for (int i = 0; i < count; ++i)
        stock[input+i] = (int32_t)draw(&state) / 0x1p25f;
    for (int i = 0; i < order; ++i)
        stock[taps+i] = (int32_t)draw(&state) / 0x1p37f;
    if (seed == mixed_payloads) {
        static const uint32_t edge[] = {0, 0x80000000, 1, 0x807fffff,
            0x7f800000, 0xff800000, 0x7fc05a35, 0xffd12345, 0x7f837654, 0xff840987};
        for (int i = 0; i < arena; ++i) {
            uint32_t index = draw(&state);
            if ((index >> 28) < 4)
                memcpy(stock + i, edge + (index % (sizeof(edge)/sizeof(*edge))), sizeof(float));
        }
    }
    if (seed == flushed_padding) {
        /* All four history samples are zero. Only the unused packed lane
         * subtracts zero from the subnormal coefficient. */
        memset(stock, 0, sizeof(stock));
        stock[taps] = stock[taps+1] = 1;
        stock[taps+2] = 0x1p-149f;
        for (int i = 0; i < count; ++i) stock[input+i] = i+1;
    }
    memcpy(checked, stock, sizeof(stock));
    fesetround(rounding);
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    stock_celp_lp_synthesis_filterf(stock+out, stock+taps, stock+input, count, order);
    int expected_flags = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    ff_celp_lp_synthesis_filterf(checked+out, checked+taps, checked+input, count, order);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    if (flags == expected_flags && !memcmp(stock, checked, sizeof(stock)))
        return 0;
    int i = 0;
    while (i < arena && !memcmp(stock+i, checked+i, sizeof(float))) ++i;
    uint32_t expected = 0, actual = 0;
    if (i != arena) {
        memcpy(&expected, stock + i, sizeof(expected));
        memcpy(&actual, checked + i, sizeof(actual));
    }
    fprintf(stderr, "pole count=%d order=%d layout=%d seed=%u round=%d sample=%d "
                    "expected=%08" PRIx32 " checked=%08" PRIx32 " flags=%x/%x\n",
            count, order, layout, seed, rounding, i-out, expected, actual, expected_flags, flags);
    return 1;
}

int main(void)
{
    const int lengths[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 22, 30, 63, 64, 65, 128, 639, 640};
    const int orders[] = {4, 6, 10, 12, 16, 32, 50};
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    unsigned cases = 0;
    for (unsigned m = 0; m < sizeof(modes)/sizeof(*modes); ++m)
        for (unsigned k = 0; k < sizeof(orders)/sizeof(*orders); ++k)
            for (unsigned n = 0; n < sizeof(lengths)/sizeof(*lengths); ++n)
                for (unsigned seed = 17; seed <= mixed_payloads; ++seed)
                    for (int layout = 0; layout < 13; ++layout, ++cases)
                        if (compare(lengths[n], orders[k], layout, modes[m], seed))
                            return 1;
#if defined(__SSE__)
    unsigned saved_csr = _mm_getcsr();
    /* Flush subnormal results and keep subnormal inputs (DAZ bit 6 clear). */
    _mm_setcsr((saved_csr | _MM_FLUSH_ZERO_ON) & ~(1u << 6));
    int failed = compare(4, 4, 0, FE_TONEAREST, flushed_padding);
    _mm_setcsr(saved_csr);
    if (failed) return 1;
    ++cases;
#endif
    printf("%u all-pole filter calls matched, including aliased writes and FP flags\n", cases);
    return 0;
}
