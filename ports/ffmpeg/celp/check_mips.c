/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/celp_filters.h"
#include "libavutil/intfloat.h"

void stock_celp_filter_init(CELPFContext *);
void stock_celp_lp_synthesis_filterf(float *, const float *, const float *, int, int);
void stock_celp_lp_zero_synthesis_filterf(float *, const float *, const float *, int, int);

static uint32_t fcsr(void)
{
    uint32_t value;
    __asm__ volatile ("cfc1 %0,$31" : "=r"(value));
    return value;
}

static void set_fcsr(uint32_t value)
{
    __asm__ volatile ("ctc1 %0,$31" :: "r"(value) : "memory");
}

static uint32_t step(uint32_t *seed)
{
    *seed = *seed * UINT32_C(1664525) + UINT32_C(1013904223);
    return *seed;
}

static void fill(float *dst, int count, int edge, uint32_t seed)
{
    static const uint32_t special[] = {
        0x00000000, 0x80000000, 1, 0x80000002, 0x007fffff, 0x00800000,
        0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc03456, 0x7f812345
    };
    for (int i = 0; i < count; i++) {
        uint32_t r = step(&seed);
        uint32_t v = (r & 0x807fffff) | ((UINT32_C(119) + ((r >> 23) % 11)) << 23);
        if (edge && (i % 7 == 0 || edge == 2))
            v = special[(r >> 12) % (sizeof(special) / sizeof(*special))];
        memcpy(dst + i, &v, sizeof(v));
    }
}

typedef void (*Filter)(float *, const float *, const float *, int, int);

int main(void)
{
    const int orders[] = { 4, 6, 10, 16, 20, 36, 5, 9 };
    const int counts[] = { 0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 40, 64, 80 };
    enum { CELLS = 320, OUT = 126 };
    const int inputs[] = { 230, OUT, OUT-3, OUT+2, 45, OUT-1, OUT+6, OUT };
    const int taps[]   = {  32,  30,    32,    30, OUT, OUT+2, OUT-4, OUT };
    CELPFContext stock, candidate;
    stock_celp_filter_init(&stock);
    ff_celp_filter_init(&candidate);
    const int specialized = HAVE_MIPSFPU && HAVE_INLINE_ASM && !HAVE_MIPS32R6 && !HAVE_MIPS64R6;
    if ((stock.celp_lp_synthesis_filterf != stock_celp_lp_synthesis_filterf) != specialized ||
        (stock.celp_lp_zero_synthesis_filterf != stock_celp_lp_zero_synthesis_filterf) != specialized ||
        (candidate.celp_lp_synthesis_filterf != ff_celp_lp_synthesis_filterf) != specialized ||
        (candidate.celp_lp_zero_synthesis_filterf != ff_celp_lp_zero_synthesis_filterf) != specialized)
        return 2;
    printf("CELPFContext selected %s callbacks\n", specialized ? "MIPS" : "generic");
    if (!specialized)
        return 0;
    uint32_t initial = fcsr();
    unsigned cases = 0, bad = 0, values_bad = 0, flags_bad = 0;
    unsigned by_count[2][sizeof(counts)/sizeof(*counts)] = { 0 };
    for (unsigned which = 0; which < 2; which++) {
        Filter reference = which ? stock.celp_lp_zero_synthesis_filterf : stock.celp_lp_synthesis_filterf;
        Filter checked = which ? candidate.celp_lp_zero_synthesis_filterf : candidate.celp_lp_synthesis_filterf;
        for (unsigned oi = 0; oi < sizeof(orders)/sizeof(*orders); oi++)
        for (unsigned ni = 0; ni < sizeof(counts)/sizeof(*counts); ni++)
        for (unsigned ai = 0; ai < sizeof(inputs)/sizeof(*inputs); ai++)
        for (unsigned mode = 0; mode < 4; mode++)
        for (unsigned edge = 0; edge < 3; edge++) {
            float x[CELLS], y[CELLS];
            const int order = orders[oi], count = counts[ni], a = inputs[ai], c = taps[ai];
            fill(x, CELLS, edge, UINT32_C(0x23456789) + (oi * 47 + ni) * 17 + ai);
            memcpy(y, x, sizeof(x));
            uint32_t start = (initial & ~UINT32_C(0x3ffff)) | mode;
            if ((oi + ni + ai) & 1)
                start |= 1u << 5;  /* preexisting division-by-zero flag */
            set_fcsr(start);
            reference(x + OUT, x + c, x + a, count, order);
            uint32_t observed = fcsr() & 0x7f;
            set_fcsr(start);
            checked(y + OUT, y + c, y + a, count, order);
            uint32_t result = fcsr() & 0x7f;
            set_fcsr(initial);
            int diff = memcmp(x, y, sizeof(x)) != 0;
            if (observed != result || diff) {
                by_count[which][ni]++;
                values_bad += diff != 0;
                flags_bad += observed != result;
                if (bad < 25) {
                    int i = 0;
                    for (; i < CELLS && !memcmp(x+i,y+i,sizeof(float)); i++);
                    printf("which=%u order=%d n=%d alias=%u rounding=%u edge=%u flags=%02x/%02x first=%d stock=%08x vive=%08x\n",
                           which,order,count,ai,mode,edge,observed,result,i,
                           i<CELLS?av_float2int(x[i]):0, i<CELLS?av_float2int(y[i]):0);
                }
                bad++;
            }
            cases++;
        }
    }
    for (unsigned w = 0; w < 2; w++)
        for (unsigned ni = 0; ni < sizeof(counts)/sizeof(*counts); ni++)
            if (by_count[w][ni]) printf("filter=%u count=%d mismatches=%u\n", w, counts[ni], by_count[w][ni]);
    printf("cases=%u mismatches=%u sample_mismatches=%u flag_mismatches=%u\n",cases,bad,values_bad,flags_bad);
    return bad != 0;
}
