/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libswscale/swscale_internal.h"

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    const int widths[] = { 1, 3, 4, 5, 11 }, heights[] = { 1, 2, 5 };
    SwsInternal c = { 0 };
    if (ff_sws_fill_xyztables(&c) < 0) return 1;
    for (int big = 0; big < 2; big++)
    for (int reverse = 0; reverse < 2; reverse++) {
        enum AVPixelFormat xyz = big ? AV_PIX_FMT_XYZ12BE : AV_PIX_FMT_XYZ12LE;
        enum AVPixelFormat rgb = big ? AV_PIX_FMT_RGB48BE : AV_PIX_FMT_RGB48LE;
        c.opts.src_format = reverse ? rgb : xyz;
        c.opts.dst_format = reverse ? xyz : rgb;
        ff_sws_init_xyzdsp(&c);
        for (size_t wi = 0; wi < FF_ARRAY_ELEMS(widths); wi++)
        for (size_t hi = 0; hi < FF_ARRAY_ELEMS(heights); hi++)
        for (int layout = 0; layout < 6; layout++)
        for (int signs = 0; signs < 4; signs++) {
            _Alignas(16) uint8_t bytes[1536];
            int w = widths[wi], h = heights[hi], src = 128, ds = w * 6 + 12, ss = w * 6 + 8;
            const int dests[] = { 768, src, src - 2, src + 2, src + 4, src + ss };
            if (layout == 1 || layout == 2 || layout == 3) ds = ss;
            int base = dests[layout], s0 = src, d0 = base;
            if (signs & 1) { s0 += (h - 1) * ss; ss = -ss; }
            if (signs & 2) { d0 += (h - 1) * ds; ds = -ds; }
            for (size_t i = 0; i < sizeof(bytes); i++)
                bytes[i] = (i * 47 + (i * i >> 3) + 83 * wi + 19 * signs) ^ (i >> 2);
            (reverse ? c.rgb48Toxyz12 : c.xyz12Torgb48)(&c, bytes + d0, ds, bytes + s0, ss, w, h);
            uint32_t key[] = { big, reverse, w, h, layout, signs };
            fwrite(key, sizeof(key), 1, stdout);
            fwrite(bytes, sizeof(bytes), 1, stdout);
        }
    }
#if CONFIG_SMALL
    av_free(c.xyz2rgb.gamma.in);
#endif
    return ferror(stdout);
}
