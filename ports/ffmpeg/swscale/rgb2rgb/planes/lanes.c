/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libswscale/rgb2rgb.h"

/* Independent origins and strides allow all intersections of the three planes. */
int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    ff_sws_rgb2rgb_init();
    _Alignas(64) uint8_t mem[4096];
    const int32_t status[] = {0, 0};
    const uint64_t size = sizeof(status) + sizeof(mem);
    int op, w, h, da, db, ss, as, bs;
    while (scanf("%d%d%d%d%d%d%d%d", &op, &w, &h, &da, &db, &ss, &as, &bs) == 8) {
        for (size_t i = 0; i < sizeof(mem); i++)
            mem[i] = (91 * i + (i >> 4) * 17 + i * i / 37) & 255;
        int rows = op == 2 ? 2 * h : h;
        uint8_t *d = mem + 1792 + (ss < 0 ? (1 - rows) * ss : 0);
        uint8_t *a = mem + 1792 + da + (as < 0 ? (1 - h) * as : 0);
        uint8_t *b = mem + 1792 + db + (bs < 0 ? (1 - h) * bs : 0);
        if (op == 0)
            interleaveBytes(a, b, d, w, h, as, bs, ss);
        else if (op == 1)
            deinterleaveBytes(d, a, b, w, h, ss, as, bs);
        else
            planar2x(a, d, w, h, as, ss);
        if (fwrite(&size, sizeof(size), 1, stdout) != 1 ||
            fwrite(status, sizeof(status), 1, stdout) != 1 ||
            fwrite(mem, sizeof(mem), 1, stdout) != 1 || fflush(stdout)) return 1;
    }
    return ferror(stdin) != 0;
}
