/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included only by configure's temporary executable. The native FFmpeg
 * functions are compiled in a separate translation unit with its own flags. */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "pole_api.h"
#include "probe_values.h"
#include "operand_profiles.h"
#include "libavcodec/celp_filters.h"
#ifndef VIVE_CELP_POLE_ONLY
#include "fir_api.h"
#include "fir_schedule_probe.h"
#endif

static float vive_celp_value(uint32_t *seed, float divisor)
{
    *seed = *seed * 1664525u + 1013904223u;
    return (int32_t)*seed / divisor;
}

static int vive_celp_pole_matches(uint64_t schedule, int group, int inverted, int count,
                                  int order, int rounding, uint32_t seed, int witness)
{
    float input[128], taps[64], stock[192], checked[192];
    fesetround(FE_TONEAREST);
    for (int i = 0; i < order; ++i) {
        taps[i] = vive_celp_value(&seed, 0x1p37f);
        stock[i] = vive_celp_value(&seed, 0x1p10f);
    }
    for (int i = 0; i < count; ++i)
        input[i] = vive_celp_value(&seed, 0x1p11f);
    if (witness >= 0) {
        /* (1+2^-23)(1-2^-23) is just below 1. Cancellation exposes
         * both an early product rounding and its sign in directed modes. */
        memset(taps, 0, order * sizeof(float));
        memset(stock, 0, order * sizeof(float));
        memset(input, 0, count * sizeof(float));
        input[0] = 1.f;
        taps[witness] = 0x1.000002p0f;
        stock[order-1-witness] = 0x1.fffffcp-1f;
    }
    if (witness == -2) {
        for (int i = 0; i < order; ++i) {
            taps[i] = av_int2float(vive_celp_probe_bits(&seed));
            stock[i] = av_int2float(vive_celp_probe_bits(&seed));
        }
        for (int i = 0; i < count; ++i)
            input[i] = av_int2float(vive_celp_probe_bits(&seed));
    }
    memcpy(checked, stock, order * sizeof(float));
    fesetround(rounding);
    feclearexcept(FE_ALL_EXCEPT);
    ff_celp_lp_synthesis_filterf(stock + order, taps, input, count, order);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    if (!vive_celp_disjoint((const uint8_t *)input, count * sizeof(float),
                            (const uint8_t *)taps, order * sizeof(float),
                            (uint8_t *)checked, (order + count) * sizeof(float),
                            count, order, HAVE_BIGENDIAN, schedule, group, inverted))
        return 0;
    return fetestexcept(FE_ALL_EXCEPT) == flags &&
           !memcmp(stock, checked, (count + order) * sizeof(float));
}

static uint64_t vive_celp_pole_operands(int block, int group, int inverted)
{
    static const uint64_t operands[] = {
        0,
        VIVE_CELP_SPLIT_NANS(VIVE_CELP_GNU_SSE_RANKS),
        VIVE_CELP_SPLIT_NANS(VIVE_CELP_GNU_VECTOR_RANKS),
        VIVE_CELP_SPLIT_NANS(VIVE_CELP_CLANG_SSE_RANKS),
        VIVE_CELP_SPLIT_NANS(VIVE_CELP_CLANG_AVX_RANKS),
        VIVE_CELP_FUSED_NANS(VIVE_CELP_CLANG_FMA_RANKS),
        VIVE_CELP_ORDERED_INPUTS(VIVE_CELP_GNU_VECTOR_RANKS),
    };
    for (size_t i = 0; i < sizeof(operands) / sizeof(*operands); ++i) {
        uint64_t schedule = operands[i] | block;
        int trial;
        for (trial = 0; trial < 128; ++trial) {
            int count = 1 + trial % 13, order = 4 + 2 * (trial % 8);
            if (!vive_celp_pole_matches(schedule, group, inverted, count, order,
                                        FE_TONEAREST, 0x5a6b7c8d + trial, -2))
                break;
        }
        if (trial == 128)
            return schedule;
    }
    puts("/* All-pole NaN operand priority was not identified for this compiler. */");
    return block;
}

static int vive_celp_tail_matches(int schedule, int group, int inverted)
{
    const int orders[] = {4, 6, 10, 16, 32, 50};
    for (size_t i = 0; i < sizeof(orders) / sizeof(*orders); ++i)
        for (int tap = 0; tap < orders[i]; ++tap)
            if (!vive_celp_pole_matches(schedule, group, inverted, 1, orders[i], FE_DOWNWARD, 17, tap) ||
                !vive_celp_pole_matches(schedule, group, inverted, 1, orders[i], FE_UPWARD, 18, tap))
                return 0;
    return 1;
}

#ifndef VIVE_CELP_POLE_ONLY
static int vive_celp_fir_matches(int group, int order, int rounding)
{
    enum { count = 11 };
    float input[64 + count], taps[64], stock[count], checked[count];
    uint32_t seed = 8309;
    fesetround(FE_TONEAREST);
    for (int i = 0; i < order + count; ++i)
        input[i] = vive_celp_value(&seed, 0x1p11f);
    for (int i = 0; i < order; ++i)
        taps[i] = vive_celp_value(&seed, 0x1p29f);
    fesetround(rounding);
    feclearexcept(FE_ALL_EXCEPT);
    ff_celp_lp_zero_synthesis_filterf(stock, taps, input + order, count, order);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    if (!vive_celp_fir((const uint8_t *)input, (count + order) * sizeof(float), NULL, 0,
                       (const uint8_t *)taps, order * sizeof(float), NULL, 0,
                       (uint8_t *)checked, sizeof(checked), 0, 0, 0, 0, order, group, HAVE_BIGENDIAN))
        return 0;
    return fetestexcept(FE_ALL_EXCEPT) == flags && !memcmp(stock, checked, sizeof(stock));
}

#endif

int main(void)
{
    int block;
    for (block = 0; block < 4; ++block)
        if (vive_celp_pole_matches(block, 0, 0, 128, 12, FE_UPWARD, 17, -1) &&
            vive_celp_pole_matches(block, 0, 0, 128, 12, FE_DOWNWARD, 18, -1) &&
            vive_celp_pole_matches(block, 0, 0, 16, 4, FE_UPWARD, 17, -1))
            break;
    if (block == 4) return 1;
    if (!vive_celp_pole_matches(block, 0, 0, 0, 12, FE_TONEAREST, 17, -1)) {
        block |= 4;
        if (!vive_celp_pole_matches(block, 0, 0, 0, 12, FE_TONEAREST, 17, -1)) return 1;
    }

    /* The codec with the largest tested predictor is G.728 (50 taps). */
    int group = 0, inverted = 0, fir = 0;
    if (!vive_celp_tail_matches(block, 0, 0)) {
        for (group = 1; group <= 64; group *= 2) {
            for (inverted = 0; inverted <= 1; ++inverted)
                if (vive_celp_tail_matches(block, group, inverted)) break;
            if (inverted <= 1) break;
        }
        if (group > 64) return 1;
    }
    const int orders[] = {4, 6, 10, 16, 32, 50};
#ifndef VIVE_CELP_POLE_ONLY
    for (fir = 0; fir <= 64; fir = fir ? 2 * fir : 1) {
        size_t i = 0;
        for (; i < sizeof(orders) / sizeof(*orders); ++i)
            if (!vive_celp_fir_matches(fir, orders[i], FE_UPWARD) ||
                !vive_celp_fir_matches(fir, orders[i], FE_DOWNWARD)) break;
        if (i == sizeof(orders) / sizeof(*orders)) break;
    }
    if (fir > 64) return 1;
    vive_celp_report_operands(fir);
#endif
    uint64_t schedule = vive_celp_pole_operands(block, group, inverted);
    printf("#define VIVE_CELP_BLOCK_SCHEDULE UINT64_C(%" PRIu64 ")\n#define VIVE_CELP_TAIL_GROUP %d\n"
           "#define VIVE_CELP_NEGATIVE_TAIL_PRODUCT %d\n#define VIVE_CELP_FIR_SPLIT_GROUP %d\n",
           schedule, group, inverted, fir);
    return 0;
}
