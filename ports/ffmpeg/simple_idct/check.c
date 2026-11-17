/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/simple_idct.h"

typedef void (*IDCTBlock)(int16_t *);
typedef void (*IDCTPixels)(uint8_t *, ptrdiff_t, int16_t *);
typedef struct Shape {
    IDCTBlock block;
    IDCTPixels pixels;
    int width, height, depth, wide;
} Shape;

static const Shape shapes[] = {
#define FIXED(d) {ff_simple_idct_int16_##d##bit, NULL, 8,8,d,0}, \
                 {NULL, ff_simple_idct_put_int16_##d##bit, 8,8,d,0}, \
                 {NULL, ff_simple_idct_add_int16_##d##bit, 8,8,d,0}
    FIXED(8), FIXED(10), FIXED(12),
#undef FIXED
    {NULL,ff_simple_idct_put_int32_10bit,8,8,10,1},
    {NULL,ff_simple_idct248_put,8,8,8,0}, {NULL,ff_simple_idct84_add,8,4,8,0},
    {NULL,ff_simple_idct48_add,4,8,8,0}, {NULL,ff_simple_idct44_add,4,4,8,0}
};

static uint32_t next(uint32_t *state)
{
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static void fill_block(uint8_t *data, unsigned pattern, int wide, uint32_t *state)
{
    for (int i = 0; i < 64; i++) {
        uint32_t raw = next(state);
        int32_t value = (int16_t)(raw >> 16);
        if (wide)
            value = (int32_t)(raw & 0x1ffff) - 0x10000;
        switch (pattern % 8) {
        case 0: value = 0; break;
        case 1: value = i == 0 ? value : 0; break;
        case 2: value = i == (int)(pattern & 63) ? value : 0; break;
        case 3: value = (i & 7) == 0 ? value : 0; break;
        case 4: value /= 32; break;
        case 5: value = (i & 1) ? -32768 : 32767; break;
        }
        if (wide) memcpy(data + 4 * i, &value, 4);
        else {
            int16_t coefficient = value;
            memcpy(data + 2 * i, &coefficient, 2);
        }
    }
}

int main(void)
{
    for (unsigned shape = 0; shape < sizeof(shapes) / sizeof(*shapes); shape++) {
        const Shape *f = &shapes[shape];
        for (unsigned seed = 0; seed < 48; seed++) {
            for (int layout = 0; layout < (f->block ? 1 : 5); layout++) {
                alignas(32) uint8_t coefficients[256 + 64], plane[32 * 10 + 64];
                uint8_t *data = coefficients + 32;
                uint32_t state = 1234 + seed * 937 + shape;
                memset(coefficients, 0xac, sizeof(coefficients));
                fill_block(data, seed, f->wide, &state);
                for (unsigned j = 0; j < sizeof(plane); j++)
                    plane[j] = next(&state) >> 24;
                int sample_bytes = 1 + (f->depth > 8);
                int strides[] = {f->width * sample_bytes, 26, -26, 31, -31};
                int stride = strides[layout];
                int first = 32 + (stride < 0 ? (f->height - 1) * 32 : 0);
                if (f->block)
                    f->block((int16_t *)data);
                else
                    f->pixels(plane + first, stride, (int16_t *)data);
                fwrite(coefficients, 1, sizeof(coefficients), stdout);
                fwrite(plane, 1, sizeof(plane), stdout);
            }
        }
    }
    return ferror(stdout);
}
