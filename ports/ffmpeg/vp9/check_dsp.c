/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/vp9dsp.h"
#include "libavcodec/vp9.h"

static uint32_t random_state = 0xc09e42b7;
static uint32_t draw(void)
{
    random_state ^= random_state << 13;
    random_state ^= random_state >> 17;
    return random_state ^= random_state << 5;
}

static void sample(uint8_t *p, int bytes, unsigned v)
{
    if (bytes == 1) *p = v;
    else memcpy(p, &(uint16_t){ v }, 2);
}

static void equal(const void *stock, const void *vive, size_t len, const char *family,
                  int bpp, unsigned trial, unsigned kind, unsigned shape)
{
    if (memcmp(stock, vive, len)) {
        fprintf(stderr, "%s at depth %d, case %u, kind %u, shape %u\n", family, bpp, trial, kind, shape);
        exit(1);
    }
}

typedef void (*Edge)(uint8_t *, ptrdiff_t, int, int, int);

static Edge deblock(const VP9DSPContext *d, unsigned kind, unsigned direction)
{
    if (kind < 3) return d->loop_filter_8[kind][direction];
    if (kind == 3) return d->loop_filter_16[direction];
    return d->loop_filter_mix2[(kind - 4) / 2][kind & 1][direction];
}

static void check_depth(int bpp)
{
    const unsigned bytes = 1 + (bpp > 8), peak = (1u << bpp) - 1, scale = 1u << (bpp - 8);
    VP9DSPContext original = { 0 }, registered = { 0 };
    if (bpp == 8) ff_vp9dsp_init_8(&original);
    else if (bpp == 10) ff_vp9dsp_init_10(&original);
    else ff_vp9dsp_init_12(&original);
    ff_vp9dsp_init(&registered, bpp, 1);

    static uint8_t source[160 * 160 * 2], seed[80 * 72 * 2], a[sizeof(seed)], b[sizeof(seed)];
    for (unsigned i = 0; i < 160 * 160; i++) sample(source + bytes * i, bytes, draw() & peak);
    for (unsigned i = 0; i < 80 * 72; i++) sample(seed + bytes * i, bytes, draw() & peak);
    for (unsigned t = 0; t < 960; t++) {
        unsigned width = t % 5, kind = t / 5 % 4, avg = t / 20 % 2, axes = t / 40 % 4;
        unsigned mx = draw() & 15, my = draw() & 15, h = t % 11 ? 1 + draw() % 64 : 64;
        ptrdiff_t sp = (t & 1 ? 160 : -160) * (int)bytes, dp = (t & 2 ? 80 : -80) * (int)bytes;
        const uint8_t *src = source + ((sp < 0 ? 152 : 7) * 160 + 8) * bytes;
        const int origin = ((dp < 0 ? 67 : 3) * 80 + 4) * bytes;
        memcpy(a, seed, sizeof(a)); memcpy(b, seed, sizeof(b));
        if (t / 160 % 2) {
            int dx = 1 + draw() % 32, dy = 1 + draw() % 32;
            original.smc[width][kind][avg](a + origin, dp, src, sp, h, mx, my, dx, dy);
            registered.smc[width][kind][avg](b + origin, dp, src, sp, h, mx, my, dx, dy);
        } else {
            original.mc[width][kind][avg][axes & 1][axes >> 1](a + origin, dp, src, sp, h, mx, my);
            registered.mc[width][kind][avg][axes & 1][axes >> 1](b + origin, dp, src, sp, h, mx, my);
        }
        equal(a, b, sizeof(a), "motion interpolation", bpp, t, kind, width);

        unsigned tx = t % 5, n = tx == 4 ? 4 : 4 << tx, type = t / 5 % 4;
        int32_t c[1024], d[1024];
        for (unsigned i = 0; i < 1024; i++) c[i] = (int32_t)draw();
        if (t % 9) for (unsigned i = 0; i < n * n; i++) {
            const int v = (int)(draw() % (4 * peak + 1)) - 2 * (int)peak;
            if (bytes == 1) memcpy((uint8_t *)c + 2 * i, &(int16_t){ v }, 2);
            else c[i] = v;
        }
        int eob = t % 7 ? 2 + draw() % (n * n - 1) : 1;
        memcpy(d, c, sizeof(d)); memcpy(a, seed, sizeof(a)); memcpy(b, seed, sizeof(b));
        original.itxfm_add[tx][type](a + origin, dp, (int16_t *)c, eob);
        registered.itxfm_add[tx][type](b + origin, dp, (int16_t *)d, eob);
        equal(a, b, sizeof(a), "inverse transform", bpp, t, type, tx);
        equal(c, d, sizeof(c), "coefficient clearing", bpp, t, type, tx);

        unsigned mode = t % N_INTRA_PRED_MODES, size = t / N_INTRA_PRED_MODES % 4;
        const uint8_t *top = source + bytes * (36 + t), *left = source + bytes * (104 + t);
        memcpy(a, seed, sizeof(a)); memcpy(b, seed, sizeof(b));
        original.intra_pred[size][mode](a + origin, dp, left, top);
        registered.intra_pred[size][mode](b + origin, dp, left, top);
        equal(a, b, sizeof(a), "intra prediction", bpp, t, mode, size);

        kind = t % 8;
        const unsigned dir = t / 8 % 2;
        const int center_row = dp < 0 ? 47 : 19, at = (center_row * 80 + 19) * bytes;
        for (unsigned y = 0; y < 72; y++) for (unsigned x = 0; x < 80; x++) {
            const int cross = dir ? (dp < 0 ? center_row - (int)y : (int)y - center_row) : (int)x - 19;
            unsigned v = peak / 2 + (cross >= 0 ? 8 * scale : 0);
            if (t % 5 == 1) v += (cross < -4 || cross > 3) ? 8 * scale : 0;
            if (t % 5 == 2) v += draw() % (8 * scale);
            if (t % 5 == 3) v = draw() & peak;
            sample(a + bytes * (y * 80 + x), bytes, v);
        }
        memcpy(b, a, sizeof(b));
        unsigned edge = 60, interior = 20, high = 4;
        if (kind >= 4) { edge |= 85 << 8; interior |= 14 << 8; high |= 2 << 8; }
        deblock(&original, kind, dir)(a + at, dp, edge, interior, high);
        deblock(&registered, kind, dir)(b + at, dp, edge, interior, high);
        equal(a, b, sizeof(a), "deblocking", bpp, t, kind, dir);
    }
}

int main(void)
{
    for (int bpp = 8; bpp <= 12; bpp += 2) check_depth(bpp);
    puts("Matched 11,520 registered VP9 DSP operations against FFmpeg's scalar reference.");
    return 0;
}
