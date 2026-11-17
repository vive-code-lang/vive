/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/celp_filters.h"

/* Link the unmodified pinned celp_filters.c separately, renaming its public
 * symbols at compilation so both implementations can receive identical calls. */
void stock_celp_convolve_circ(int16_t *, const int16_t *, const int16_t *, int);
int stock_celp_lp_synthesis_filter(int16_t *, const int16_t *, const int16_t *,
                                   int, int, int, int, int);

enum { ARENA = 320, OUT = 64 };
static unsigned convolution_cases, synthesis_cases, refused_cases, partial_cases;
static uint32_t state = 0x67968a65;

static uint32_t next_word(void)
{
    state = state * 1664525u + 1013904223u;
    return state;
}

static void fill(int16_t *data)
{
    for (int i = 0; i < ARENA; i++)
        data[i] = (int16_t)(next_word() >> 16);
}

static void compare(const char *kind, const int16_t *a, const int16_t *b,
                    int n, int order, int input, int filter)
{
    for (int i = 0; i < ARENA; i++)
        if (a[i] != b[i]) {
            fprintf(stderr, "%s len=%d order=%d input=%d filter=%d cell=%d got=%d expected=%d\n",
                    kind, n, order, input, filter, i, a[i], b[i]);
            exit(1);
        }
}

static void conv(int16_t *baseline, int n, int input, int filter)
{
    int16_t a[ARENA], b[ARENA];
    memcpy(a, baseline, sizeof(a));
    memcpy(b, baseline, sizeof(b));
    stock_celp_convolve_circ(b + OUT, b + input, b + filter, n);
    ff_celp_convolve_circ(a + OUT, a + input, a + filter, n);
    compare("convolve", a, b, n, 0, input, filter);
    convolution_cases++;
}

static int synth(int16_t *baseline, int n, int order, int input, int filter,
                 int halt, int shift, int rounder)
{
    int16_t a[ARENA], b[ARENA];
    memcpy(a, baseline, sizeof(a));
    memcpy(b, baseline, sizeof(b));
    int expected = stock_celp_lp_synthesis_filter(b + OUT, b + filter, b + input,
                                                  n, order, halt, shift, rounder);
    int got = ff_celp_lp_synthesis_filter(a + OUT, a + filter, a + input,
                                         n, order, halt, shift, rounder);
    if (got != expected) {
        fprintf(stderr, "synthesis len=%d order=%d input=%d filter=%d halt=%d shift=%d rounder=%d got=%d expected=%d\n",
                n, order, input, filter, halt, shift, rounder, got, expected);
        exit(1);
    }
    compare("synthesis", a, b, n, order, input, filter);
    refused_cases += expected != 0;
    synthesis_cases++;
    return got;
}

int main(void)
{
    const int lengths[] = { 0, 1, 3, 9, 22, 40, 60 };
    const int orders[] = { 0, 1, 4, 10, 16 };
    const int inputs[] = { 162, OUT, OUT-1, OUT+1, OUT-12, OUT+9 };
    const int filters[] = { 235, OUT, OUT-1, OUT+1, OUT-12, OUT+9 };
    const int rounders[] = { 0, 0x800, 0xfff, 4096, INT_MAX, INT_MIN };
    int16_t data[ARENA];
    for (unsigned l = 0; l < sizeof(lengths)/sizeof(*lengths); l++) {
        int n = lengths[l];
        for (unsigned i = 0; i < sizeof(inputs)/sizeof(*inputs); i++) {
            for (unsigned f = 0; f < sizeof(filters)/sizeof(*filters); f++) {
                int in = inputs[i], filter = filters[f];
                fill(data);
                conv(data, n, in, filter);
                /* G.729D/G.729 fixed excitation uses sparse pulses. */
                for (int k = 0; k < n; k++)
                    data[in+k] = k % 11 == 3 ? INT16_MAX : 0;
                conv(data, n, in, filter);
                fill(data);
                for (unsigned o = 0; o < sizeof(orders)/sizeof(*orders); o++)
                    for (int halt = 0; halt <= 1; halt++)
                        for (unsigned r = 0; r < sizeof(rounders)/sizeof(*rounders); r++)
                            synth(data, n, orders[o], in, filter, halt,
                                  (int[]){0, 0, 0, 1, 15, 31}[r], rounders[r]);
            }
        }
    }
    /* Force refusal at each position, including the first and last, in both
     * directions. Inspect the original output tail against the untouched arena. */
    for (int sign = -1; sign <= 1; sign += 2) {
        for (int pos = 0; pos < 40; pos++) {
            int16_t before[ARENA];
            fill(data);
            memset(data + 162, 0, 40 * sizeof(*data));
            memset(data + 235, 0, 10 * sizeof(*data));
            data[162 + pos] = sign > 0 ? INT16_MAX : INT16_MIN;
            memcpy(before, data, sizeof(before));
            if (synth(data, 40, 10, 162, 235, 1, 0, sign * 4096) != 1)
                return 2;
            int status = ff_celp_lp_synthesis_filter(data + OUT, data + 235, data + 162,
                                                     40, 10, 1, 0, sign * 4096);
            if (status != 1 || memcmp(data + OUT + pos, before + OUT + pos,
                                      (ARENA - OUT - pos) * sizeof(*data)))
                return 3;
            for (int i = 0; i < pos; i++)
                if (data[OUT + i] != sign)
                    return 4;
            partial_cases++;
        }
    }
    /* Codec call shapes including G.729's in-place postfilter, RA144's
     * refusal mode, and G.723.1's shifted rounded synthesis. */
    fill(data);
    synth(data, 22, 10, OUT, 235, 0, 0, 0x800);
    synth(data, 40, 10, 162, 235, 1, 0, 0xfff);
    synth(data, 60, 10, 162, 235, 0, 1, 4096);
    /* Repeated maximal products wrap the original 32-bit accumulator. */
    for (int i = 0; i < ARENA; i++)
        data[i] = INT16_MIN;
    for (int halt = 0; halt <= 1; halt++)
        synth(data, 40, 10, 162, 235, halt, 0, 0x800);
    printf("convolution=%u synthesis=%u refused=%u deliberate_partial_writes=%u\n",
           convolution_cases, synthesis_cases, refused_cases, partial_cases);
    return 0;
}
