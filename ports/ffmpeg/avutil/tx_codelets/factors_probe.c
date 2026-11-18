/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <fenv.h>
#include "libavutil/tx_priv.h"
#include "tx_template.c"

#ifdef TX_FLOAT
#define VIVE_TX_ROOT(name) name##_f32
#elif defined(TX_DOUBLE)
#define VIVE_TX_ROOT(name) name##_f64
#else
#define VIVE_TX_ROOT(name) name##_q31
#endif
#include "factors.h"

typedef void (*Factor)(TXComplex *, TXComplex *, ptrdiff_t);
static void fill(TXComplex *data, int count, uint32_t *seed, int regime)
{
    for (int i = 0; i < 2 * count; i++) {
        *seed = *seed * 1664525u + 1013904223u;
        int32_t x = *seed;
        if (regime == 3) {
#ifdef TX_DOUBLE
            static const uint64_t bits[] = { 0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x8000000000000001),
                UINT64_C(0x000fffffffffffff), UINT64_C(0x8010000000000000),
                UINT64_C(0x3ff0000000000001), UINT64_C(0xbfefffffffffffff) };
#elif defined(TX_FLOAT)
            static const uint32_t bits[] = { 0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x80800000, 0x3f800001, 0xbf7fffff };
#else
            static const uint32_t bits[] = { 0, 0x80000000, 1, 0x7fffffff, 0x3fffffff, 0x40000000, 0x40000001, 0xbfffffff };
#endif
            memcpy((uint8_t *)data + (size_t)i * sizeof(TXSample), &bits[*seed >> 29], sizeof(TXSample));
            continue;
        }
#ifdef TX_INT32
        TXSample sample = regime == 0 ? x : regime == 1 ? x >> 10 : (i & 1) ? INT32_MAX : INT32_MIN;
#else
        TXSample sample = regime == 0 ? (TXSample)((double)x / 34783.0) :
                          regime == 1 ? (TXSample)ldexp((double)x, (i % 21) * 2 - 39) :
                                        (TXSample)((i & 2) ? 0.5 : -0.5);
#endif
        memcpy((uint8_t *)data + (size_t)i * sizeof(sample), &sample, sizeof(sample));
    }
}

int main(void)
{
    static const struct { int n, perm; Factor stock; } kernels[] = {
        {3, 0, fft3}, {5, 0, fft5}, {5, 1, fft5_m1}, {5, 2, fft5_m2},
        {5, 3, fft5_m3}, {7, 0, fft7}, {9, 0, fft9}, {15, 0, fft15},
    };
    const int strides[] = {-3, -1, 1, 2, 5};
    const int overlap[] = {0, 2, -2, 1, -1, 6}; /* offsets in scalar samples */
    uint32_t seed = 0x426317ab;
    unsigned cases = 0, failures = 0;
    TXComplex a[192], b[192], src[15];
    for (size_t f = 0; f < FF_ARRAY_ELEMS(kernels); f++) {
        int n = kernels[f].n;
        const TXSample *weights = n == 7 ? TX_TAB(ff_tx_tab_7) : n == 9 ? TX_TAB(ff_tx_tab_9) : TX_TAB(ff_tx_tab_53);
#if !defined(TX_INT32)
        fesetround(FE_TONEAREST);
#endif
        TX_TAB(ff_tx_init_tabs)(n);
        for (int mode = 0; mode < 4; mode++) for (unsigned seed_i = 0; seed_i < 7; seed_i++)
        for (size_t s = 0; s < FF_ARRAY_ELEMS(strides); s++) for (size_t v = 0; v <= FF_ARRAY_ELEMS(overlap); v++) {
            const int inside = v < FF_ARRAY_ELEMS(overlap);
            TXComplex *out_a = a + 80, *out_b = b + 80;
            TXComplex *in_a = inside ? (TXComplex *)((uint8_t *)out_a + overlap[v] * (ptrdiff_t)sizeof(TXSample)) : src;
            TXComplex *in_b = inside ? (TXComplex *)((uint8_t *)out_b + overlap[v] * (ptrdiff_t)sizeof(TXSample)) : src;
            memset(a, 0x2b, sizeof(a));
            fill(in_a, n, &seed, mode);
            memcpy(b, a, sizeof(a));
#if !defined(TX_INT32)
            /* Vary arithmetic rounding independently of the table and input. */
            const int rounds[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
            fesetround(rounds[(seed_i + s + v) % FF_ARRAY_ELEMS(rounds)]);
#endif
            kernels[f].stock(out_a, in_a, strides[s]);
            if (!ff_vive_fft_factor(out_b, in_b, strides[s], n, kernels[f].perm, weights)) return 2;
            if (memcmp(a, b, sizeof(a))) {
                if (!failures) {
                    for (int k = 0; k < 384; ++k) {
                        uint64_t expected = 0, observed = 0;
                        memcpy(&expected, (uint8_t *)a + k*sizeof(TXSample), sizeof(TXSample));
                        memcpy(&observed, (uint8_t *)b + k*sizeof(TXSample), sizeof(TXSample));
                        if (expected != observed) {
                            fprintf(stderr, "length %d perm %d stride %d overlap %zd seed %u regime %d lane %d: %llx != %llx\n",
                                    n, kernels[f].perm, strides[s], inside ? (ptrdiff_t)overlap[v] : (ptrdiff_t)99,
                                    seed_i, mode, k - 160, (unsigned long long)expected, (unsigned long long)observed);
                            break;
                        }
                    }
                }
                failures++;
            }
            cases++;
        }
    }
    printf("%u cases, %u differences\n", cases, failures);
    return failures != 0;
}
