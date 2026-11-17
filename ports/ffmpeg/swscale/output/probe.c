/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

static int extended_plane(enum AVPixelFormat fmt)
{
    return isSemiPlanarYUV(fmt) || isDataInHighBits(fmt) ||
           fmt == AV_PIX_FMT_GRAYF32LE || fmt == AV_PIX_FMT_GRAYF32BE;
}

static void emit(const uint32_t header[6], const uint8_t *data, size_t n)
{
    fwrite(header, sizeof(*header), 6, stdout);
    fwrite(data, 1, n, stdout);
}

int main(int argc, char **argv)
{
    const int round_modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const int widths[] = {1, 7, 19, 63, 64, 67};
    const int16_t filters[][4] = {{4096, 0, 0, 0}, {-288, 512, 2048, 1824},
                                  {1024, 3072, 0, 0}, {8192, -4096, 0, 0}};
    const uint8_t dither[] = {112, 1, 95, 16, 48, 79, 32, 64};
    static SwsInternal ctx;
    for (int fmt = 0; fmt < AV_PIX_FMT_NB; fmt++) {
        if (!sws_isSupportedOutput(fmt)) continue;
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
        if (argc == 2) {
            if (!strcmp(argv[1], "--outputs") || extended_plane(fmt)) puts(desc->name);
            continue;
        }
        if (!extended_plane(fmt)) continue;
        int bits = (desc->flags & AV_PIX_FMT_FLAG_FLOAT) ? 16 : desc->comp[0].depth;
        int source_bytes = bits == 16 ? 4 : 2;
        yuv2planar1_fn one = NULL;
        yuv2planarX_fn many = NULL;
        yuv2interleavedX_fn uv = NULL;
        yuv2packed1_fn packed_one = NULL;
        yuv2packed2_fn packed_two = NULL;
        yuv2packedX_fn packed_many = NULL;
        yuv2anyX_fn any = NULL;
        ctx.opts.dst_format = fmt;
        ff_sws_init_output_funcs(&ctx, &one, &many, &uv, &packed_one, &packed_two, &packed_many, &any);
        uint32_t storage[2][4][72];
        const int16_t *planes[2][4];
        for (int p = 0; p < 2; p++) {
            for (int t = 0; t < 4; t++) {
                uint8_t *row = (uint8_t *)storage[p][t];
                planes[p][t] = (const int16_t *)row;
                for (int x = 0; x < 72; x++) {
                    int v = (x * 7117 + t * 83177 + p * 721) % 624231 - 25000;
                    if (source_bytes == 4) {
                        memcpy(row + x * 4, &v, 4);
                    } else {
                        int16_t s = (int16_t)v;
                        memcpy(row + x * 2, &s, 2);
                    }
                }
            }
        }
        for (int mode = 0; mode < 4; mode++) {
            if (fesetround(round_modes[mode])) return 2;
            for (unsigned w = 0; w < sizeof(widths) / sizeof(*widths); w++) {
                int width = widths[w];
                for (int kind = 0; kind < 3; kind++) {
                    if (kind == 2 && !uv) continue;
                    for (int f = 0; f < (kind == 0 ? 1 : 4); f++) {
                        uint8_t bytes[64 + 72 * 8 + 64];
                        memset(bytes, 0xd7, sizeof(bytes));
                        uint8_t *dst = bytes + 64;
                        int taps = f == 0 ? 1 : (f == 1 ? 4 : 2);
                        if (kind == 0) one(planes[0][0], dst, width, dither, w & 7);
                        if (kind == 1) many(filters[f], taps, planes[0], dst, width, dither, w & 7);
                        if (kind == 2) uv(fmt, dither, filters[f], taps, planes[0], planes[1], dst, width);
                        uint32_t rec[] = {fmt, kind, width, f, mode, sizeof(bytes)};
                        emit(rec, bytes, sizeof(bytes));
                    }
                }
            }
        }
    }
    return ferror(stdout);
}
