/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/data.h"
#include "libavcodec/vvc/dsp.h"

void ff_stock_vvc_dsp_init(VVCDSPContext *dsp, int depth);
enum { PITCH = 176, ROWS = 40 };
static _Alignas(64) uint8_t pixels[PITCH * ROWS * 2];
static _Alignas(64) uint8_t output[2][PITCH * ROWS * 2];

static int probe(int d)
{
    VVCDSPContext stock = {0}, base = {0}, installed = {0};
    av_force_cpu_flags(0);
    ff_stock_vvc_dsp_init(&stock, d);
    ff_vvc_dsp_init(&base, d);
    av_force_cpu_flags(-1);
    ff_vvc_dsp_init(&installed, d);
    const VVCInterDSPContext *ops[] = { &stock.inter, &installed.inter };
    int unit = 1 + (d > 8), count = 0;
    for (unsigned i = 0; i < PITCH * ROWS; i++) {
        int v = ((i * 12593) ^ (i / PITCH * 941083)) & ((1 << d) - 1);
        if (unit == 1) pixels[i] = v;
        else ((uint16_t *)pixels)[i] = v;
    }
    for (int c = 0; c < 2; c++)
        for (int slot = 0; slot < 7; slot++)
            for (int my = 0; my < 2; my++)
                for (int mx = 0; mx < 2; mx++) {
                    int w = 2 << slot, banks = c ? 3 : 7, phases = c ? 32 : 16;
#define CHECK_ENTRY(op) do {                                                        \
    if (base.inter.op[c][slot][my][mx] != installed.inter.op[c][slot][my][mx] ||     \
        base.inter.op[c][slot][my][mx] == stock.inter.op[c][slot][my][mx]) {         \
        fprintf(stderr, "unexpected " #op " registration depth %d c%d width%d\n", d, c, w); \
        return -1;                                                                  \
    }                                                                               \
} while (0)
                    CHECK_ENTRY(put); CHECK_ENTRY(put_uni); CHECK_ENTRY(put_uni_w);
#undef CHECK_ENTRY
                    for (int p = 0; p < phases; p++) {
                        int q = (5 * p + 3 * slot) % phases;
                        int b = (p + slot) % banks, z = (3 * p + slot) % banks;
                        const int8_t *hf = c ? ff_vvc_inter_chroma_filters[b][p] : ff_vvc_inter_luma_filters[b][p];
                        const int8_t *vf = c ? ff_vvc_inter_chroma_filters[z][q] : ff_vvc_inter_luma_filters[z][q];
                        if (!mx) hf = NULL;
                        if (!my) vf = NULL;
                        int h = (int[]){ 1, 3, 4, 7, 12, 16 }[(p + slot) % 6];
                        int negsrc = (p + my) & 1, negdst = (p + mx) & 2;
                        ptrdiff_t ss = (negsrc ? -PITCH : PITCH) * unit;
                        ptrdiff_t ds = (negdst ? -PITCH : PITCH) * unit;
                        uint8_t *src = pixels + ((negsrc ? 30 : 6) * PITCH + 12) * unit;
                        int denom = p % 8, weight = (p * 31 % 245) - 116, off = (q * 19 % 247) - 119;
                        for (int mode = 0; mode < 3; mode++) {
                            memset(output, 0x8d, sizeof(output));
                            for (int i = 0; i < 2; i++) {
                                uint8_t *dst = output[i] + 32 + (negdst ? (h - 1) * PITCH * unit : 0);
                                if (mode == 0)
                                    ops[i]->put[c][slot][my][mx]((int16_t *)(output[i] + 32), src, ss, h, hf, vf, w);
                                else if (mode == 1)
                                    ops[i]->put_uni[c][slot][my][mx](dst, ds, src, ss, h, hf, vf, w);
                                else
                                    ops[i]->put_uni_w[c][slot][my][mx](dst, ds, src, ss, h, denom, weight, off, hf, vf, w);
                            }
                            if (memcmp(output[0], output[1], sizeof(output[0]))) {
                                fprintf(stderr, "depth %d, %dx%d, component %d axes %d%d mode %d phases %d/%d\n",
                                        d, w, h, c, mx, my, mode, p, q);
                                return -1;
                            }
                            count++;
                        }
                    }
                }
    return count;
}

int main(void)
{
    int total = 0;
    for (int depth = 8; depth <= 12; depth += 2) {
        int n = probe(depth);
        if (n < 0) return 1;
        total += n;
    }
    printf("%d guarded pixel comparisons and 504 real callback registrations across 8/10/12-bit VVC\n", total);
    return 0;
}
