/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* A 31-line top-field tile has complete pairs. An extra tile in a 33-line
 * frame repeats the last line of its own field. A one-line frame supplies
 * the same physical line to both pictures. */
#include <stdio.h>
#include "aw_encoder_vive.h"

static unsigned sample(const uint8_t *p, int big)
{
    return p[big] | (unsigned)p[!big] << 8;
}

static int check(int height, int tile, int field, int value, int reversed, int big)
{
    uint8_t plane[33 * 32], out[512];
    int stride = reversed ? -32 : 32;
    int origin = reversed ? (height - 1) * 32 : 0;
    for (int y = 0; y < height; ++y) {
        unsigned v = 7;
        if (y == height - 2) v = 97;
        if (y == height - 1) v = 513;
        for (int x = 0; x < 16; ++x) {
            uint8_t *p = plane + origin + y * stride + 2 * x;
            p[big] = v & 255;
            p[!big] = v >> 8;
        }
    }
    size_t bytes = (size_t)height * 32;
    if (!vive_prores_aw_blocks(plane, bytes, out, sizeof(out), origin, stride, 16, height,
                               0, tile, 1, 0, field, 1, big))
        return 0;
    for (int i = 0; i < 256; ++i)
        if (sample(out + 2 * i, big) != (i % 64 == 0 ? 32 * value : 0))
            return 0;
    if (!vive_prores_aw_alpha_samples(plane, bytes, out, sizeof(out), origin, stride,
                                       16, height, 0, tile, 1, field, big))
        return 0;
    for (int i = 0; i < 256; ++i)
        if (sample(out + 2 * i, big) != (value << 6))
            return 0;
    return 1;
}

int main(void)
{
    static const struct { int height, tile, field, sample; } cases[] = {
        {31, 0, 1, 7}, {33, 1, 1, 513}, {33, 1, 2, 97}, {1, 0, 1, 513}, {1, 0, 2, 513}
    };
    for (int reverse = 0; reverse <= 1; ++reverse)
        for (int big = 0; big <= 1; ++big)
            for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i)
                if (!check(cases[i].height, cases[i].tile, cases[i].field,
                           cases[i].sample, reverse, big)) {
                    fprintf(stderr, "height=%d field=%d reversed=%d big=%d\n",
                            cases[i].height, cases[i].field, reverse, big);
                    return 1;
                }
    return 0;
}
