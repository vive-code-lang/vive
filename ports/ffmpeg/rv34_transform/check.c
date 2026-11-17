/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "libavcodec/rv34dsp.h"
#include "rv34_transform_adapter.h"

/* Sorenson's original functions are private to its decoder translation unit. */
#define svq3_luma_dc_dequant_idct_c stock_svq3_luma
#define svq3_add_idct_c stock_svq3_add
#include "stock_svq3.h"
#undef svq3_luma_dc_dequant_idct_c
#undef svq3_add_idct_c

typedef struct Block {
    int16_t coeff[16];
    int16_t dc[256];
    uint8_t pixels[224];
} Block;

static uint32_t random_word(void)
{
    static uint32_t state = 30129;
    state = state * 1664525U + 1013904223U;
    return state;
}

int main(void)
{
    RV34DSPContext rv;
    av_force_cpu_flags(0);
    ff_rv34dsp_init(&rv);
    for (unsigned i = 0; i < 2400; ++i) {
        Block seed;
        for (int j = 0; j < 16; ++j) {
            int v = (int16_t)(random_word() >> 16);
            if (i % 5 < 2)
                v = (int8_t)v;
            if (i % 5 == 3)
                v = j == i % 16 ? (i & 1 ? INT16_MIN : INT16_MAX) : 0;
            seed.coeff[j] = v;
        }
        for (int j = 0; j < 256; ++j)
            seed.dc[j] = random_word() >> 16;
        for (size_t j = 0; j < sizeof(seed.pixels); ++j)
            seed.pixels[j] = random_word() >> 24;
        int stride = 4 + i % 51;
        if (i % 3 == 1)
            stride = -stride;
        int origin = 11 + (stride < 0 ? -3 * stride : 0), qp = i % 32, mode = i % 3;
        for (int transform = 0; transform < 6; ++transform) {
            Block a = seed, b = seed;
            uint8_t *sa = a.pixels + origin, *sb = b.pixels + origin;
            switch (transform) {
            case 0:
                rv.rv34_inv_transform(a.coeff);
                rv34_inv_transform_noround_c(b.coeff);
                break;
            case 1:
                rv.rv34_inv_transform_dc(a.coeff);
                rv34_inv_transform_dc_noround_c(b.coeff);
                break;
            case 2:
                rv.rv34_idct_add(sa, stride, a.coeff);
                rv34_idct_add_c(sb, stride, b.coeff);
                break;
            case 3:
                rv.rv34_idct_dc_add(sa, stride, a.coeff[0]);
                rv34_idct_dc_add_c(sb, stride, b.coeff[0]);
                break;
            case 4:
                stock_svq3_luma(a.dc, a.coeff, qp);
                svq3_luma_dc_dequant_idct_c(b.dc, b.coeff, qp);
                break;
            case 5:
                stock_svq3_add(sa, a.coeff, stride, qp, mode);
                svq3_add_idct_c(sb, b.coeff, stride, qp, mode);
                break;
            }
            if (memcmp(&a, &b, sizeof(a))) {
                fprintf(stderr, "transform %d mismatched at input %u (stride %d, qp %d, dc %d)\n",
                        transform, i, stride, qp, mode);
                return 1;
            }
        }
    }
    puts("14,400 blocks matched across six transforms, including coefficient and plane padding");
    return 0;
}
