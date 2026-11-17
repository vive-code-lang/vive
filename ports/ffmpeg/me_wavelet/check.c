/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/me_cmp.h"
#include "libavcodec/snow_dwt.h"
#include "libavutil/intreadwrite.h"

void stock_dwt(DWTELEM *, DWTELEM *, int, int, int, int, int);
void stock_bank(MECmpContext *);
int stock_w53_32(MPVEncContext *, const uint8_t *, const uint8_t *, ptrdiff_t, int);
int stock_w97_32(MPVEncContext *, const uint8_t *, const uint8_t *, ptrdiff_t, int);
#define ff_spatial_dwt stock_dwt
#define ff_dsputil_init_dwt stock_bank
#define w53_8_c stock_w53_8
#define w97_8_c stock_w97_8
#define w53_16_c stock_w53_16
#define w97_16_c stock_w97_16
#define ff_w53_32_c stock_w53_32
#define ff_w97_32_c stock_w97_32
#include "libavcodec/snow_dwt.c"
#undef ff_spatial_dwt
#undef ff_dsputil_init_dwt
#undef w53_8_c
#undef w97_8_c
#undef w53_16_c
#undef w97_16_c
#undef ff_w53_32_c
#undef ff_w97_32_c
#include "me_wavelet_adapter.h"

enum { MAX_W = 64, MAX_H = 62, MAX_PITCH = MAX_W + 9, CELLS = MAX_PITCH * MAX_H + 16 };
static uint32_t rng = 0x913fd93;
static uint32_t draw(void)
{
    rng ^= rng << 13; rng ^= rng >> 17; return rng ^= rng << 5;
}

static void transforms(unsigned trial)
{
    static int data[2][CELLS], temp[2][MAX_W];
    static uint8_t swapped[4 * CELLS], line[4 * MAX_W];
    int w = 2 + draw() % (MAX_W - 1), h = 2 + draw() % (MAX_H - 1);
    int pitch = w + draw() % 10, origin = 7;
    if (trial & 1) { origin += (h - 1) * pitch; pitch = -pitch; }
    int max_levels = 0;
    while ((FFMIN(w, h) >> (max_levels + 1)) != 0) max_levels++;
    int levels = trial % 3 ? max_levels : draw() % (max_levels + 1);
    int kind = trial % 31 == 0 ? 2 : (trial >> 1) & 1;
    for (int i = 0; i < CELLS; i++) {
        int v = (int)(draw() & 32767) - 16384;
        data[0][i] = data[1][i] = v;
        AV_WB32(swapped + 4 * i, v);
    }
    for (int i = 0; i < MAX_W; i++) {
        int v = (int)(draw() & 65535) - 32768;
        temp[0][i] = temp[1][i] = v;
        AV_WB32(line + 4 * i, v);
    }
    stock_dwt(data[0] + origin, temp[0], w, h, pitch, kind, levels);
    ff_spatial_dwt(data[1] + origin, temp[1], w, h, pitch, kind, levels);
    if (!vive_snow_forward_dwt(swapped, sizeof(swapped), line, sizeof(line),
                               origin, w, h, pitch, kind, levels, 1))
        exit(1);
    for (int i = 0; i < CELLS; i++) {
        if (data[0][i] != data[1][i] || data[0][i] != (int32_t)AV_RB32(swapped + 4 * i)) {
            fprintf(stderr, "trial %u %dx%d stride %d transform %d level %d cell %d: %d / %d / %d\n",
                    trial, w, h, pitch, kind, levels, i, data[0][i], data[1][i],
                    (int32_t)AV_RB32(swapped + i * 4));
            exit(1);
        }
    }
    for (int i = 0; i < MAX_W; i++)
        if (temp[0][i] != temp[1][i] || temp[0][i] != (int32_t)AV_RB32(line + 4 * i)) {
            fprintf(stderr, "trial %u transform work row at %d\n", trial, i);
            exit(1);
        }
}

int main(void)
{
    enum { TRIALS = 384 };
    MECmpContext stock = {0}, checked = {0};
    stock_bank(&stock); ff_dsputil_init_dwt(&checked);
    for (unsigned trial = 0; trial < TRIALS; trial++) {
        transforms(trial);
        uint8_t a[32 * 50 + 8], b[sizeof(a)];
        for (int i = 0; i < sizeof(a); i++) {
            a[i] = trial & 4 ? draw() : i * 7;
            b[i] = trial & 8 ? draw() : a[i];
        }
        for (int size = 8; size <= 32; size *= 2) {
            int pitch = size + draw() % 19, offset = draw() % 8;
            if (trial & 1) { offset += (size - 1) * pitch; pitch = -pitch; }
            for (int kind = 0; kind < 2; kind++) {
                int result[2];
                for (int k = 0; k < 2; k++) {
                    const MECmpContext *bank = k ? &checked : &stock;
                    me_cmp_func f = size < 32 ? (kind ? bank->w53 : bank->w97)[size == 8] :
                                    kind ? (k ? ff_w53_32_c : stock_w53_32) :
                                           (k ? ff_w97_32_c : stock_w97_32);
                    result[k] = f(NULL, a + offset, b + offset, pitch, size);
                }
                if (result[0] != result[1]) {
                    fprintf(stderr, "trial %u %dx%d wavelet %d scores %d/%d\n",
                            trial, size, size, kind, result[0], result[1]);
                    return 1;
                }
            }
        }
    }
    printf("%d forward decompositions and %d registered wavelet scores matched FFmpeg\n",
           TRIALS, 6 * TRIALS);
    return 0;
}
