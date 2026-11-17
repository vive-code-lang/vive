/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/h261.c"
#include <vive_h261_filter.h>

typedef struct Planes { uint8_t y[1072], cb[368], cr[368]; } Planes;

int main(void)
{
    uint32_t state = 914875;
    for (unsigned i = 0; i < 2048; i++) {
        unsigned dy = 16 + i % 49, dc = 8 + (i / 7) % 33, off = i % 17;
        size_t yn = 15 * dy + 16, cn = 7 * dc + 8;
        unsigned y0 = i & 1 ? 0 : 15 * dy, c0 = i & 2 ? 0 : 7 * dc;
        ptrdiff_t ys = y0 ? -(ptrdiff_t)dy : (ptrdiff_t)dy, cs = c0 ? -(ptrdiff_t)dc : (ptrdiff_t)dc;
        Planes stock, vive;
        uint8_t *raw = (uint8_t *)&stock, scratch[128];
        for (unsigned j = 0; j < sizeof(stock); j++) {
            state = state * 1664525 + 1013904223;
            switch (i % 4) {
            case 0: raw[j] = 255 * ((j / 3 + j % 7) & 1); break;
            case 1: raw[j] = i >> 4; break;
            case 2: raw[j] = j % 16 == 1 ? 255 : 0; break;
            default: raw[j] = state >> 24; break;
            }
        }
        vive = stock;
        MpegEncContext s = { .linesize = ys, .uvlinesize = cs, .mtype = MB_TYPE_H261_FIL,
                             .dest = { stock.y + off + y0, stock.cb + off + c0, stock.cr + off + c0 } };
        ff_h261_loop_filter(&s);
        if (!vive_h261_filter_macroblock(vive.y + off, yn, vive.cb + off, cn, vive.cr + off, cn,
                                         scratch, sizeof(scratch), y0, (uint64_t)ys, c0, (uint64_t)cs) ||
            memcmp(&vive, &stock, sizeof(vive))) {
            fprintf(stderr, "macroblock %u differs at strides %td, %td\n", i, ys, cs);
            return 1;
        }
    }
    puts("2048 matching macroblocks including exterior pixels and forward/reverse strides");
    return 0;
}
