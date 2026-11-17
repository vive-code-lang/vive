/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/rv34dsp.h"

void checked_rv30dsp_init(RV34DSPContext *);

static uint32_t random_word(void)
{
    static uint32_t state = 17437;
    state = state * 1664525U + 1013904223U;
    return state;
}

static void predict(RV34DSPContext *ctx, int chroma, int slot, int avg, uint8_t *dst,
                    const uint8_t *src, int stride, int height, int fx, int fy)
{
    if (chroma) {
        h264_chroma_mc_func f = avg ? ctx->avg_chroma_pixels_tab[slot] : ctx->put_chroma_pixels_tab[slot];
        f(dst, src, stride, height, fx, fy);
    } else {
        qpel_mc_func *table = avg ? ctx->avg_pixels_tab[slot] : ctx->put_pixels_tab[slot];
        table[4 * fy + fx](dst, src, stride);
    }
}

int main(void)
{
    RV34DSPContext oracle = { 0 }, checked = { 0 };
    uint8_t src[2048], initial[2048], a[2048], b[2048];
    unsigned tests[2] = { 0 };
    av_force_cpu_flags(0);
    ff_rv30dsp_init(&oracle);
    checked_rv30dsp_init(&checked);
    for (int seed = 0; seed < 48; ++seed) {
        int pitch = 24 + seed % 17;
        int stride = seed & 1 ? -pitch : pitch;
        int origin = (stride < 0 ? 24 : 4) * pitch + 4;
        for (unsigned i = 0; i < sizeof(src); ++i) {
            int v = random_word() >> 24;
            switch (seed % 6) {
            case 0: v = seed & 2 ? 0 : 255; break;
            case 1: v = ((i % pitch) ^ (i / pitch)) & 1 ? 0 : 255; break;
            case 2: v = (i % pitch) % 4 == seed % 4 ? 255 : 0; break;
            case 3: v = (i / pitch) % 4 == seed % 4 ? 255 : 0; break;
            }
            src[i] = v;
            initial[i] = random_word() >> 24;
        }
        for (int chroma = 0; chroma <= 1; ++chroma) {
            int phases = chroma ? 8 : 3;
            for (int mode = 0; mode < (chroma ? 8 : 4); ++mode) {
                int slot = mode & 1, avg = mode >> 1 & 1;
                int height = chroma ? (mode & 4 ? 8 : 4) : 16 >> slot;
                for (int y = 0; y < phases; ++y) {
                    for (int x = 0; x < phases; ++x) {
                        memcpy(a, initial, sizeof(a));
                        memcpy(b, initial, sizeof(b));
                        predict(&oracle, chroma, slot, avg, a + origin, src + origin, stride, height, x, y);
                        predict(&checked, chroma, slot, avg, b + origin, src + origin, stride, height, x, y);
                        ++tests[chroma];
                        if (memcmp(a, b, sizeof(a))) {
                            fprintf(stderr, "mismatch: seed %d chroma %d mode %d phase %d,%d\n",
                                    seed, chroma, mode, x, y);
                            return 1;
                        }
                    }
                }
            }
        }
    }
    printf("%u luma and %u chroma blocks matched through stock and checked RV30 tables\n", tests[0], tests[1]);
    return 0;
}
