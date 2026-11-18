/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/celp_filters.h"
#include "libavutil/intfloat.h"

void stock_celp_lp_zero_synthesis_filterf(float *, const float *, const float *, int, int);
void stock_celp_circ_addf(float *, const float *, const float *, int, float, int);

enum { ARENA = 288, OUTPUT = 100 };
static uint32_t state = 0xa492a3b9;
static unsigned trials[3];

static uint32_t next_word(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static uint32_t sample(unsigned bank)
{
    static const uint32_t edges[] = {
        0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0xbf800001, 0x3f7ffffe,
        0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc01918, 0xffc01e2a,
        0x7fa03aa1, 0xffa03bb2
    };
    uint32_t word = next_word();
    if (bank == 0)
        return (word & 0x807fffffU) | ((120 + word % 11) << 23);
    if (bank == 1)
        return edges[word % (sizeof(edges) / sizeof(*edges))];
    return word;
}

static void compare(int fir, int count, int parameter, int input, int other, unsigned bank)
{
    _Alignas(64) float stock[ARENA], checked[ARENA];
    for (int i = 0; i < ARENA; i++)
        stock[i] = av_int2float(sample(bank));
    memcpy(checked, stock, sizeof(stock));
    float gain = av_int2float(bank == 1 ? sample(1) : 0xbf800001);
    feclearexcept(FE_ALL_EXCEPT);
    if (fir)
        stock_celp_lp_zero_synthesis_filterf(stock + OUTPUT, stock + other, stock + input, count, parameter);
    else
        stock_celp_circ_addf(stock + OUTPUT, stock + input, stock + other, parameter, gain, count);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    if (fir)
        ff_celp_lp_zero_synthesis_filterf(checked + OUTPUT, checked + other, checked + input, count, parameter);
    else
        ff_celp_circ_addf(checked + OUTPUT, checked + input, checked + other, parameter, gain, count);
    int got = fetestexcept(FE_ALL_EXCEPT);
    if (memcmp(stock, checked, sizeof(stock)) || flags != got) {
        int i = 0;
        while (i < ARENA && !memcmp(stock + i, checked + i, sizeof(float))) i++;
        fprintf(stderr, "%s count=%d parameter=%d input=%d other=%d bank=%u mode=%d cell=%d "
                "stock=%08x checked=%08x flags=%x/%x\n", fir ? "FIR" : "circle",
                count, parameter, input - OUTPUT, other - OUTPUT, bank, fegetround(), i - OUTPUT,
                i < ARENA ? av_float2int(stock[i]) : 0, i < ARENA ? av_float2int(checked[i]) : 0, flags, got);
        exit(1);
    }
    trials[bank]++;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    const int counts[] = { 0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 33 };
    const int orders[] = { -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 15, 16, 17, 31, 32, 33 };
    const int offsets[] = { -64, -17, -15, -3, 0, 1, 4, 15, 16, 64 };
    for (size_t m = 0; m < sizeof(modes) / sizeof(*modes); m++) {
        if (fesetround(modes[m])) return 2;
        for (unsigned bank = 0; bank < 3; bank++)
            for (size_t n = 0; n < sizeof(counts) / sizeof(*counts); n++)
                for (size_t a = 0; a < sizeof(offsets) / sizeof(*offsets); a++)
                    for (size_t b = 0; b < sizeof(offsets) / sizeof(*offsets); b++) {
                        int input = OUTPUT + offsets[a], other = OUTPUT + offsets[b];
                        for (size_t t = 0; t < sizeof(orders) / sizeof(*orders); t++)
                            compare(1, counts[n], orders[t], input, other, bank);
                        for (int lag = 0; lag <= counts[n]; lag++)
                            compare(0, counts[n], lag, input, other, bank);
                    }
    }
    printf("CELP FIR and circular addition: %u finite, %u IEEE edge and %u arbitrary-word calls\n",
           trials[0], trials[1], trials[2]);
    return 0;
}
