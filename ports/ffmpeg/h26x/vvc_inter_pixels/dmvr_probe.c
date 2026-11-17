/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <string.h>
#include "libavcodec/vvc/ctu.h"
#include "probe.h"

void vvci_probe_dmvr(const VVCInterDSPContext *inter, int depth)
{
    static const int shape[][2] = { { 1, 1 }, { 12, 12 }, { 20, 12 }, { 12, 20 }, { 20, 20 } };
    enum { SIDE = 20, STRIDE = 29 };
    uint16_t samples[(SIDE + 1) * STRIDE];
    int16_t dest[SIDE * MAX_PB_SIZE + 2];
    int16_t first[(SIDE + 4) * MAX_PB_SIZE], second[(SIDE + 4) * MAX_PB_SIZE];
    const unsigned mask = (1u << depth) - 1;
    unsigned state = 0xad71ef40;
    for (int i = 0; i < (SIDE + 1) * STRIDE; i++) {
        state = state * 1664525u + 1013904223u;
        unsigned v = i % 5 == 0 ? mask : i % 7 == 0 ? 0 : (state >> 16) & mask;
        if (depth == 8) ((uint8_t *)samples)[i] = v;
        else samples[i] = v;
    }
    for (int s = 0; s < sizeof(shape) / sizeof(*shape); s++) {
        const int w = shape[s][0], h = shape[s][1], unit = depth == 8 ? 1 : 2;
        const size_t bytes = ((h - 1) * MAX_PB_SIZE + w + 2) * sizeof(*dest);
        for (int reverse = 0; reverse <= 1; reverse++) {
            const uint8_t *src = (uint8_t *)samples + reverse * h * STRIDE * unit;
            const ptrdiff_t stride = (reverse ? -STRIDE : STRIDE) * unit;
            for (int my = 0; my < 16; my++) {
                for (int mx = 0; mx < 16; mx++) {
                    memset(dest, 0xa5, bytes);
                    inter->dmvr[!!my][!!mx](dest + 1, src, stride, h, mx, my, w);
                    vvci_observe("dmvr", dest, bytes);
                }
            }
        }
    }

    for (int i = 0; i < (SIDE + 4) * MAX_PB_SIZE; i++) {
        state = state * 1664525u + 1013904223u;
        first[i] = i % 13 == 0 ? INT16_MIN : (int16_t)(state >> 16);
        second[i] = i % 13 == 0 ? INT16_MAX : (int16_t)state;
    }
    static const int blocks[][2] = { { 8, 8 }, { 8, 16 }, { 16, 8 }, { 16, 16 }, { 5, 7 } };
    for (int s = 0; s < sizeof(blocks) / sizeof(*blocks); s++) {
        for (int dy = 0; dy <= 4; dy++) {
            for (int dx = 0; dx <= 4; dx++) {
                int sad = inter->sad(first, second, dx, dy, blocks[s][0], blocks[s][1]);
                vvci_observe("dmvr-sad", &sad, sizeof(sad));
            }
        }
    }
}
