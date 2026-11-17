/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/fixed_dsp.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"

AVFixedDSPContext *checked_fixed_dsp(int bit_exact);

typedef struct {
    _Alignas(32) int32_t v[5][320];
} Samples;

static void init(Samples *s, int pattern, unsigned seed)
{
    for (unsigned row = 0; row < 5; row++)
        for (unsigned i = 0; i < 320; i++) {
            seed = seed * 1664525u + 1013904223u;
            int value = (int)(seed >> 6) - (1 << 25);
            if (pattern)
                value = (i & 7) == 0 ? (row & 1 ? INT_MIN : INT_MAX) :
                        ((i & 7) == 1 ? -16384 : (int)(seed & 1023) - 512);
            s->v[row][i] = value;
        }
}

enum { MUL, ADD, REVERSE, WINDOW, SCALED, DOT, BUTTERFLIES };

static int run(AVFixedDSPContext *dsp, Samples *s, int op, int n, unsigned mask, int shift, int backwards)
{
    int32_t *dst = s->v[0] + 32;
    const int32_t *a = mask & 1 ? dst : s->v[1] + 32;
    const int32_t *b = mask & 2 ? dst : s->v[2] + 32;
    const int32_t *c = mask & 4 ? dst : s->v[3] + 32;
    if (backwards) {
        if (mask & 1) a += 8;
        if (mask & 2) b -= 8;
        if (mask & 4) c += 8;
    }
    switch (op) {
    case MUL:       dsp->vector_fmul(dst, a, b, n); break;
    case ADD:       dsp->vector_fmul_add(dst, a, b, c, n); break;
    case REVERSE:   dsp->vector_fmul_reverse(dst, a, b, n); break;
    case WINDOW:    dsp->vector_fmul_window(dst, a, b, c, n); break;
    case SCALED:    dsp->vector_fmul_window_scaled((int16_t *)dst, a, b, c, n, shift); break;
    case DOT:       return dsp->scalarproduct_fixed(a, b, n);
    case BUTTERFLIES: dsp->butterflies_fixed(dst, s->v[1] + 32, n); break;
    }
    return 0;
}

int main(void)
{
    unsigned cases = 0;
    for (int dispatch = 0; dispatch < 2; dispatch++) {
        av_force_cpu_flags(dispatch ? -1 : 0);
        AVFixedDSPContext *stock = avpriv_alloc_fixed_dsp(1), *checked = checked_fixed_dsp(1);
        const int lengths[] = {16, 48, 128}, shifts[] = {0, 1, 7, 16, 24, 31};
        for (int op = MUL; op <= BUTTERFLIES; op++)
            for (unsigned mask = 0; mask < (op == BUTTERFLIES ? 1 : 8); mask++)
                for (int offset = 0; offset <= (!dispatch && op <= REVERSE && mask); offset++)
                    for (unsigned size = 0; size < sizeof(lengths)/sizeof(*lengths); size++)
                        for (unsigned scale = 0; scale < (op == SCALED ? sizeof(shifts)/sizeof(*shifts) : 1); scale++)
                            for (int pattern = 0; pattern <= (op != DOT && op != ADD); pattern++) {
                                Samples a, b;
                                init(&a, pattern, 17 + 103 * size + mask);
                                b = a;
                                int left = run(stock, &a, op, lengths[size], mask, shifts[scale], offset);
                                int right = run(checked, &b, op, lengths[size], mask, shifts[scale], offset);
                                if (left != right || memcmp(&a, &b, sizeof(a))) {
                                    fprintf(stderr, "op %d n %d alias mask %u offset %d shift %d pattern %d dispatch %d\n",
                                            op, lengths[size], mask, offset, shifts[scale], pattern, dispatch);
                                    return 1;
                                }
                                cases++;
                            }
        av_free(stock);
        av_free(checked);
    }
    printf("%u stock/Surface fixed-point callback comparisons matched\n", cases);
    return 0;
}
