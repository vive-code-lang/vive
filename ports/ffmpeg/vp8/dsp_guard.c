/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "libavcodec/vp8dsp.h"
#include "vp8_dsp_adapter.h"

static uint32_t state = 6386;
static unsigned next(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static void motion(const VP8DSPContext *stock, const VP8DSPContext *vive,
                   int wi, int h, int x, int y, int linear, int ss, int ds)
{
    int w = 16 >> wi;
    int l = x && !linear ? 2 - (x & 1) : 0, t = y && !linear ? 2 - (y & 1) : 0;
    int a = -t * ss, b = (h - 1 + t + !!y) * ss;
    int lo = FFMIN(a, b) - l, sn = FFMAX(a, b) + w + l + !!x - lo;
    int last = (h - 1) * ds, dbase = -FFMIN(last, 0), dn = abs(last) + w;
    uint8_t *pixels = malloc(sn), *expect = malloc(dn), *actual = malloc(dn);
    int yi = y ? 2 - (y & 1) : 0, xi = x ? 2 - (x & 1) : 0;
    vp8_mc_func ref = (linear ? stock->put_vp8_bilinear_pixels_tab : stock->put_vp8_epel_pixels_tab)[wi][yi][xi];
    vp8_mc_func dut = (linear ? vive->put_vp8_bilinear_pixels_tab : vive->put_vp8_epel_pixels_tab)[wi][yi][xi];
    for (int i = 0; i < sn; i++) pixels[i] = next();
    memset(expect, 0xa7, dn);
    memcpy(actual, expect, dn);
    /* C's two-axis temporary supports heights through twice its pixel width.
     * Compose adjacent stock tiles for larger checked shapes or odd fractions
     * on width 16, where the native luma dispatch has no function. */
    int tile = ref ? w : 8;
    if (!ref) {
        av_assert0(w == 16 && !linear);
        ref = stock->put_vp8_epel_pixels_tab[1][yi][xi];
    }
    for (int row = 0; row < h; row += 2 * tile)
        for (int col = 0; col < w; col += tile)
            ref(expect + dbase + row * ds + col, ds, pixels - lo + row * ss + col,
                ss, FFMIN(h - row, 2 * tile), x, y);
    dut(actual + dbase, ds, pixels - lo, ss, h, x, y);
    av_assert0(!memcmp(expect, actual, dn));
    free(actual); free(expect); free(pixels);
}

static void filters(const VP8DSPContext *stock, const VP8DSPContext *vive, int dir,
                    int inner, int simple, int stride, int level, int flat)
{
    uint8_t original[32 * 20], candidate[sizeof(original)];
    int pos = stride > 0 ? 4 * 32 + 4 : 15 * 32 + 4;
    for (unsigned i = 0; i < sizeof(original); i++)
        original[i] = flat ? 120 + (next() % 17) : next();
    memcpy(candidate, original, sizeof(original));
    for (int i = 0; i < 2; i++) {
        const VP8DSPContext *d = i ? vive : stock;
        uint8_t *p = (i ? candidate : original) + pos;
        if (simple)
            (dir ? d->vp8_v_loop_filter_simple : d->vp8_h_loop_filter_simple)(p, stride, level);
        else {
            void (*edge)(uint8_t *, ptrdiff_t, int, int, int) =
                dir ? (inner ? d->vp8_v_loop_filter16y_inner : d->vp8_v_loop_filter16y)
                    : (inner ? d->vp8_h_loop_filter16y_inner : d->vp8_h_loop_filter16y);
            edge(p, stride, level, level / 4, level / 32);
        }
    }
    av_assert0(!memcmp(original, candidate, sizeof(original)));
}

static void coefficients(const VP8DSPContext *stock, const VP8DSPContext *vive,
                         int stride, int dc_only)
{
    uint8_t base[64], expected[64], actual[64];
    int16_t coeff[16], a[16], b[16], planes0[4][4][16], planes1[4][4][16];
    for (int i = 0; i < 64; i++) base[i] = next();
    for (int i = 0; i < 16; i++) coeff[i] = (int)(next() % 4097) - 2048;
    memcpy(expected, base, 64); memcpy(actual, base, 64);
    memcpy(a, coeff, sizeof(a)); memcpy(b, a, sizeof(b));
    int origin = stride < 0 ? -3 * stride : 0;
    (dc_only ? stock->vp8_idct_dc_add : stock->vp8_idct_add)(expected + origin, a, stride);
    (dc_only ? vive->vp8_idct_dc_add : vive->vp8_idct_add)(actual + origin, b, stride);
    av_assert0(!memcmp(a, b, sizeof(a)) && !memcmp(expected, actual, sizeof(actual)));
    memset(planes0, 0xa5, sizeof(planes0)); memcpy(planes1, planes0, sizeof(planes0));
    memcpy(a, coeff, sizeof(a)); memcpy(b, a, sizeof(b));
    (dc_only ? stock->vp8_luma_dc_wht_dc : stock->vp8_luma_dc_wht)(planes0, a);
    (dc_only ? vive->vp8_luma_dc_wht_dc : vive->vp8_luma_dc_wht)(planes1, b);
    av_assert0(!memcmp(a, b, sizeof(a)) && !memcmp(planes0, planes1, sizeof(planes0)));
}

int main(void)
{
    VP8DSPContext stock = {0}, vive;
    int mc = 0, edge = 0, coeff = 0;
    av_force_cpu_flags(0);
    ff_vp78dsp_init(&stock);
    ff_vp8dsp_init(&stock);
    vive = stock;
    vive_vp8_install(&vive);
    for (int wi = 0; wi < 3; wi++)
        for (int h = 4; h <= 16; h *= 2)
            for (int x = 0; x < 8; x++) for (int y = 0; y < 8; y++)
                for (int lin = 0; lin < 2; lin++) for (int sign = 0; sign < 4; sign++) {
                    motion(&stock, &vive, wi, h, x, y, lin, sign & 1 ? -33 : 33, sign & 2 ? -21 : 21);
                    mc++;
                }
    for (int d = 0; d < 2; d++) for (int inner = 0; inner < 2; inner++)
        for (int simple = 0; simple < 2; simple++) for (int s = 0; s < 2; s++)
            for (int level = 0; level <= 132; level += 3) for (int flat = 0; flat < 2; flat++) {
                filters(&stock, &vive, d, inner, simple, s ? -32 : 32, level, flat);
                edge++;
            }
    for (int i = 0; i < 1024; i++) for (int s = 0; s < 2; s++) for (int dc = 0; dc < 2; dc++) {
        coefficients(&stock, &vive, s ? -15 : 15, dc);
        coeff++;
    }
    printf("%d motion blocks, %d loop filter edges, %d residual and coefficient-custody pairs\n", mc, edge, coeff);
    return 0;
}
