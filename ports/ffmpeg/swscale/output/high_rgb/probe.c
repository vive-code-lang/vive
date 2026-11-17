/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

enum { samples = 40, bytes_per_plane = 34 * 8 + 32 };

static int packed(enum AVPixelFormat f)
{
    return f == AV_PIX_FMT_RGB48LE || f == AV_PIX_FMT_RGB48BE ||
           f == AV_PIX_FMT_BGR48LE || f == AV_PIX_FMT_BGR48BE ||
           f == AV_PIX_FMT_RGBA64LE || f == AV_PIX_FMT_RGBA64BE ||
           f == AV_PIX_FMT_BGRA64LE || f == AV_PIX_FMT_BGRA64BE;
}

int main(int argc, char **argv)
{
    static SwsInternal c;
    static uint8_t data[4][bytes_per_plane];
    static int32_t high[4][3][samples];
    static int16_t low[4][3][samples];
    const int16_t *rows[4][3];
    uint8_t *out[4];
    const int widths[] = {1, 2, 3, 9, 33, 34};
    const int phases[] = {0, 1, 2048, 4096};
    const int rounds[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const int16_t weights[][3] = {{4096, 0, 0}, {-622, 4400, 318},
                                  {0, 4096, 0}, {2900, 1700, -504}};
    const int32_t bounds[] = {-1, 0, 524287, 524288, -65536, 550000, 262144, 4095};
    uint32_t random = 39817;

    int dispatch = argc > 1 ? atoi(argv[1]) : 0;
#if ARCH_X86_64
    if (dispatch == 2 || dispatch == 3) {
        int flags = AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE2;
        if (dispatch == 3) flags |= AV_CPU_FLAG_SSE4;
        av_force_cpu_flags(av_get_cpu_flags() & flags);
    }
#endif
    c.opts.src_format = AV_PIX_FMT_YUV444P;
    c.srcBpc = 8;
    c.hLumFilterSize = c.hChrFilterSize = 4;
    for (int channel = 0; channel < 4; channel++) {
        out[channel] = data[channel] + 16;
        for (int j = 0; j < 3; j++)
            for (int x = 0; x < samples; x++) {
                random = random * 1664525u + 1013904223u;
                high[channel][j][x] = (x & 3) == 0 ? bounds[(channel + j + x / 4) & 7]
                                                     : (int)(random >> 12) - 262144;
                low[channel][j][x] = (int16_t)(random >> 16);
            }
    }
    for (int f = 0; f < AV_PIX_FMT_NB; f++) {
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f);
        int is_packed = packed(f);
        if (!d || !sws_isSupportedOutput(f) ||
            (!is_packed && strncmp(d->name, "gbrp", 4) && strncmp(d->name, "gbrap", 5)))
            continue;
        if ((d->flags & AV_PIX_FMT_FLAG_FLOAT) && d->comp[0].depth != 32)
            continue;
        if (argc == 2 && !strcmp(argv[1], "--formats")) {
            puts(d->name);
            continue;
        }
        int wide = is_packed || d->comp[0].depth >= 16;
        for (int k = 0; k < 4; k++)
            for (int j = 0; j < 3; j++)
                rows[k][j] = wide ? (const int16_t *)high[k][j] : low[k][j];
        for (int full = !is_packed; full <= 1; full++) {
            c.opts.dst_format = f;
            c.opts.flags = full ? SWS_FULL_CHR_H_INT : 0;
            for (int alpha = 0; alpha <= !!(d->flags & AV_PIX_FMT_FLAG_ALPHA); alpha++) {
                yuv2planar1_fn p1 = NULL;
                yuv2planarX_fn px = NULL;
                yuv2interleavedX_fn nv = NULL;
                yuv2packed1_fn one = NULL;
                yuv2packed2_fn two = NULL;
                yuv2packedX_fn many = NULL;
                yuv2anyX_fn any = NULL;
                c.needAlpha = alpha;
                ff_sws_init_output_funcs(&c, &p1, &px, &nv, &one, &two, &many, &any);
                if (dispatch) {
                    c.dstBpc = FFMIN(d->comp[0].depth, 16);
                    ff_sws_init_scale(&c);
                    one = c.yuv2packed1;
                    two = c.yuv2packed2;
                    many = c.yuv2packedX;
                    any = c.yuv2anyX;
                }
                if (is_packed ? (!one || !two || !many) : !any) {
                    fprintf(stderr, "missing row callback for %s, full=%d, alpha=%d\n", d->name, full, alpha);
                    return 2;
                }
                for (unsigned w = 0; w < sizeof(widths) / sizeof(*widths); w++) {
                    int width = widths[w];
                    for (int k = 0; k < 4; k++) {
                        const int16_t *lf = weights[k], *cf = weights[3 - k];
                        const int16_t **a = alpha ? rows[3] : NULL;
                        c.yuv2rgb_y_offset = k & 1 ? 0 : 8192;
                        c.yuv2rgb_y_coeff = k & 1 ? 8192 : 9539;
                        c.yuv2rgb_v2r_coeff = k & 1 ? 11485 : 13075;
                        c.yuv2rgb_v2g_coeff = k & 1 ? -5850 : -6660;
                        c.yuv2rgb_u2g_coeff = k & 1 ? -2820 : -3209;
                        c.yuv2rgb_u2b_coeff = k & 1 ? 14516 : 16525;
                        for (int m = 0; m < (d->comp[0].depth == 32 ? 4 : 1); m++) {
                            if (fesetround(rounds[m])) return 3;
                            for (int op = is_packed ? 0 : 3; op < (is_packed ? 3 : 4); op++) {
                                memset(data, 0xc7, sizeof(data));
                                if (op == 0) one(&c, rows[0][0], rows[1], rows[2],
                                                 a ? a[0] : NULL, out[0], width, phases[k], 3);
                                if (op == 1) two(&c, rows[0], rows[1], rows[2], a,
                                                 out[0], width, phases[3-k], phases[k], 3);
                                if (op == 2) many(&c, lf, rows[0], 3, cf, rows[1], rows[2], 3,
                                                  a, out[0], width, 3);
                                if (op == 3) any(&c, lf, rows[0], 3, cf, rows[1], rows[2], 3,
                                                 a, out, width, 3);
                                uint32_t id[] = {f, full, alpha, width, k, m, op, sizeof(data)};
                                fwrite(id, sizeof(*id), 8, stdout);
                                fwrite(data, 1, sizeof(data), stdout);
                            }
                        }
                    }
                }
            }
        }
    }
    return ferror(stdout);
}
