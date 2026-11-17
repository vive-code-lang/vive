/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/pixblockdsp.h"
#include "libavutil/cpu.h"

static void source(uint8_t *plane, size_t size, unsigned seed)
{
    for (size_t i = 0; i < size; i++) {
        seed = 1664525U * seed + 1013904223U;
        plane[i] = i % 7 ? seed >> 24 : ((i & 1) ? 255 : 0);
    }
}

int main(void)
{
    static const int depths[] = { INT_MIN, -1, 0, 7, 8, 9, 10, 12, 15, 16, 17, INT_MAX };
    static const ptrdiff_t aligned[] = { 0, 16, -16, 48, -48 };
    static const ptrdiff_t unaligned[] = { 0, 17, -17, 33, -33 };
    _Alignas(32) uint8_t left[512], right[512];
    _Alignas(32) int16_t row[96];
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? -1 : 0);
        for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); d++) {
            PixblockDSPContext ops;
            ff_pixblockdsp_init(&ops, depths[d]);
            for (int op = 0; op < 4; op++)
                for (int layout = 0; layout < 5; layout++)
                    for (int seed = 0; seed < 8; seed++) {
                        ptrdiff_t pitch = (op & 1 ? unaligned : aligned)[layout];
                        size_t first = (pitch < 0 ? -7 * pitch : 0);
                        const uint8_t *a = left + first + (op & 1 ? 3 : 0);
                        const uint8_t *b = right + first + (op & 1 ? 5 : 0);
                        int16_t *block = row + 16;
                        source(left, sizeof(left), 91 + seed);
                        source(right, sizeof(right), seed);
                        memset(row, 0xc5, sizeof(row));
                        switch (op) {
                        case 0: ops.get_pixels(block, a, pitch); break;
                        case 1: ops.get_pixels_unaligned(block, a, pitch); break;
                        case 2: ops.diff_pixels(block, a, b, pitch); break;
                        case 3: ops.diff_pixels_unaligned(block, a, b, pitch); break;
                        }
                        if (fwrite(row, sizeof(row), 1, stdout) != 1)
                            return 1;
                    }
        }
    }
    return 0;
}
