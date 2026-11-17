/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "lpc_arithmetic.h"

extern fenv_t fit_entry;
extern int fit_flags;
extern double before[32][32], after[32][32], reflection[32];
void observe(const int32_t *, int, int, int);
bool vive_cholesky(const uint8_t *, size_t, uint8_t *, size_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static unsigned lls_mode(unsigned order)
{
    unsigned a = vive_lpc_arithmetic(order);
    unsigned mode = (a >> 3 & 1) | (a >> 4 & 6) | (a >> 16 << 8);
    if ((a & 3) == 3)
        mode |= 8 | (a & 16 ? 2 : 0);
    return mode;
}

struct totals { unsigned cases, values, modes; };

static int compare_fit(const int32_t *samples, unsigned size, unsigned order, unsigned passes,
                       int override, struct totals *results)
{
    uint8_t work[18448];
    unsigned mode = override < 0 ? lls_mode(order) : (unsigned)override;
    results->modes |= 1U << (mode & 15);
    feclearexcept(FE_ALL_EXCEPT);
    observe(samples, size, order, passes);
    fesetenv(&fit_entry);
    if (passes > 1)
        for (unsigned j = 0; j < order; j++)
            AV_WL64(work + 8 * (32 * (order - 1) + j), av_double2int(before[order - 1][j]));
    if (!vive_cholesky((uint8_t *)samples, size * sizeof(*samples), work, sizeof(work),
                       size, order, passes, HAVE_BIGENDIAN, mode))
        return fprintf(stderr, "fit refused: %u samples, order %u, passes %u, mode %u\n",
                       size, order, passes, mode), 1;
    int actual_flags = fetestexcept(FE_ALL_EXCEPT);
    if (actual_flags != fit_flags)
        return fprintf(stderr, "exception flags at size %u, order %u, passes %u, mode %u: %d != %d\n",
                       size, order, passes, mode, actual_flags, fit_flags), 1;
    for (unsigned i = 0; i < order; i++) {
        for (unsigned j = 0; j <= i + 1; j++) {
            uint64_t got = j > i ? AV_RL64(work + 8192 + 8 * i)
                                 : AV_RL64(work + 8 * (32 * i + j));
            uint64_t expected = av_double2int(j > i ? reflection[i] : after[i][j]);
            if (got != expected)
                return fprintf(stderr, "samples %u order %u passes %u mode %u row %u col %u: %016llx != %016llx\n",
                               size, order, passes, mode, i, j,
                               (unsigned long long)got, (unsigned long long)expected), 1;
            results->values++;
        }
    }
    results->cases++;
    return 0;
}

int main(int argc, char **argv)
{
    const unsigned lengths[] = {13, 31, 64, 65, 257};
    const unsigned orders[] = {1, 2, 3, 4, 8, 12, 16, 24, 32};
    const unsigned pass_counts[] = {1, 2, 3, 10, 34};
    int32_t samples[511];
    struct totals results = {0};
    int override = atoi(argv[1]);
    const int directions[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    if (fesetround(directions[atoi(argv[3])]))
        return 1;
    if (atoi(argv[2]) >= 0)
        av_force_cpu_flags(atoi(argv[2]));
    for (unsigned n = 0; n < sizeof(lengths)/sizeof(*lengths); n++) {
        unsigned size = lengths[n];
        for (unsigned signal = 0; signal < 4; signal++) {
            uint32_t state = size;
            for (unsigned i = 0; i < size; i++) {
                state = state * UINT32_C(1664525) + UINT32_C(1013904223);
                samples[i] = signal == 0 ? (int32_t)(state >> 16) - 32768 :
                             signal == 1 ? 37 * (int32_t)i + 305 :
                             signal == 2 ? (int32_t)(11450 * cos(i * .37) * sin(i * .007)) :
                                           ((int)(i % 7) - 3) * 32768;
            }
            for (unsigned o = 0; o < sizeof(orders)/sizeof(*orders); o++) {
                unsigned order = orders[o];
                if (order >= size)
                    continue;
                unsigned tries = size == 13 && order == 8 ? 5 : 3;
                for (unsigned p = 0; p < tries; p++) {
                    unsigned passes = pass_counts[p];
                    if (compare_fit(samples, size, order, passes, override, &results))
                        return 1;
                }
            }
        }
    }
    /* The public FLAC reproducer exposes differences amplified by later passes. */
    static const int32_t short_noise[] = {
        8309619, -139844, 2168285, -7619610, 2891630, -31093, 1427171, -303152,
        -8199023, 4360656, 5759220, -6543249, 5615148, -3607335, 7103954, -2392921, 6929737
    };
    for (unsigned i = 0; i < 511; i++)
        samples[i] = ((int)(i % 7) - 3) * 32768;
    if (compare_fit(short_noise, 17, 16, 4, override, &results) ||
        compare_fit(samples, 511, 8, 2, override, &results))
        return 1;
    printf("{\"cases\":%u,\"coefficient_and_reflection_bits_matched\":%u,\"exception_flag_sets_matched\":%u,\"cpu_flags\":%d,\"mode_mask\":%u,\"round\":%s}\n",
           results.cases, results.values, results.cases, av_get_cpu_flags(), results.modes, argv[3]);
    return 0;
}
