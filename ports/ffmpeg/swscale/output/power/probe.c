/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libswscale/swscale_internal.h"

int main(int argc, char **argv)
{
    const enum AVPixelFormat formats[] = { AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY9LE, AV_PIX_FMT_GRAY10BE,
        AV_PIX_FMT_GRAY12LE, AV_PIX_FMT_GRAY14BE, AV_PIX_FMT_GRAY16LE, AV_PIX_FMT_GRAYF32LE,
        AV_PIX_FMT_GRAYF32BE, AV_PIX_FMT_P010LE };
    const int widths[] = {1, 7, 8, 9, 15, 16, 17, 23, 25, 31, 34, 65};
    const uint8_t dither[] = { 3, 112, 51, 124, 4, 63, 92, 27 };
    const int16_t weights[] = { -641, 2307, 2793, -363 };
    _Alignas(64) int16_t narrow[4][96]; _Alignas(64) int32_t wide[4][96];
    _Alignas(64) uint8_t out[400];
    uint32_t n = 19;
    if (argc != 2) return 1;
    int mask = atoi(argv[1]);
    if (!mask) av_force_cpu_flags(0);
#if ARCH_PPC
    if (mask == 2) av_force_cpu_flags(av_get_cpu_flags() & AV_CPU_FLAG_ALTIVEC);
    if (mask == 3) av_force_cpu_flags(av_get_cpu_flags() & (AV_CPU_FLAG_ALTIVEC | AV_CPU_FLAG_VSX));
#endif
    for (int t = 0; t < 4; t++)
        for (int x = 0; x < 96; x++) {
            n = n * 1664525U + 1013904223U;
            narrow[t][x] = n >> 16;
            wide[t][x] = x % 9 ? (int32_t)n : INT32_MAX - 3;
        }
    for (size_t f = 0; f < FF_ARRAY_ELEMS(formats); f++) {
        SwsContext *ctx = sws_getContext(47, 11, AV_PIX_FMT_YUV444P, 37, 19, formats[f], SWS_BICUBIC,
                                         NULL, NULL, NULL);
        if (!ctx) abort();
        SwsInternal *c = sws_internal(ctx);
        int bpc = av_pix_fmt_desc_get(formats[f])->comp[0].depth;
        if (formats[f] == AV_PIX_FMT_P010LE) bpc = 10;
        for (int displacement = 0; displacement <= 16; displacement += 8) {
            const int16_t *rows[4];
            for (int t=0; t<4; t++) rows[t] = (const int16_t *)((uint8_t *)(bpc >= 16 ? (void *)wide[t] : (void *)narrow[t]) + displacement);
            for (size_t w = 0; w < FF_ARRAY_ELEMS(widths); w++) {
                for (int offset = 0; offset < 16; offset++) {
                    for (int mode = 0; mode < 2; mode++) {
                        memset(out, 0xda, sizeof(out));
                        uint8_t *dst = out + 32 + offset;
                        if (!mode) c->yuv2plane1(rows[0], dst, widths[w], dither, 3);
                        else c->yuv2planeX(weights, 4, rows, dst, widths[w], dither, 3);
                        uint32_t head[] = {f, displacement, widths[w], offset, mode};
                        fwrite(head, sizeof(head), 1, stdout);
                        fwrite(out, sizeof(out), 1, stdout);
                    }
                }
            }
        }
        sws_freeContext(ctx);
    }
    return ferror(stdout);
}
