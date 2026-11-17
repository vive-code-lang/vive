/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the selected private input callbacks without later scaling or
 * clamping hiding differences in their working samples. */
#include <stdint.h>
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

typedef struct InputRows {
    planar1_YV12_fn y, a;
    planar2_YV12_fn uv;
    planarX_YV12_fn yp, ap;
    planarX2_YV12_fn uvp;
} InputRows;

static InputRows input_rows(SwsInternal *ctx, enum AVPixelFormat format, int half)
{
    InputRows r = {0};
    ctx->opts.src_format = format;
    ctx->chrSrcHSubSample = half;
    ctx->needAlpha = 1;
    ff_sws_init_input_funcs(ctx, &r.y, &r.a, &r.uv, &r.yp, &r.ap, &r.uvp);
    return r;
}

/* All binary16 encodings and the binary32 neighbors around uint16 rounding
 * boundaries. The ambient rounding direction is part of lrintf's result. */
static void float_boundaries(SwsInternal *ctx, Half2FloatTables *halves, int mode)
{
    for (int bytes = 2; bytes <= 4; bytes += 2) {
        int width = bytes == 2 ? 65536 : 3 * 65535;
        uint8_t *src = malloc((size_t)bytes * width);
        uint8_t *dst = malloc((size_t)2 * width);
        if (!src || !dst) abort();
        InputRows r = input_rows(ctx, bytes == 2 ? AV_PIX_FMT_GRAYF16LE : AV_PIX_FMT_GRAYF32LE, 0);
        for (int i = 0; i < width; i++) {
            if (bytes == 2) {
                AV_WL16(src + (size_t)i * 2, i);
            } else {
                float x = ((i / 3) + 0.5f) / 65535.0f;
                if (i % 3 == 0) x = nextafterf(x, -INFINITY);
                if (i % 3 == 2) x = nextafterf(x, INFINITY);
                AV_WL32(src + (size_t)i * 4, av_float2int(x));
            }
        }
        r.y(dst, src, src, src, width, NULL, halves);
        uint32_t record[] = {ctx->opts.src_format, 0, 0, 4 + mode, width, 1};
        fwrite(record, sizeof(record), 1, stdout);
        fwrite(dst, 2, width, stdout);
        free(src);
        free(dst);
    }
}

static void formats(SwsInternal *ctx)
{
    for (int fmt = 0; fmt < AV_PIX_FMT_NB; fmt++) {
        if (!sws_isSupportedInput(fmt)) continue;
        for (int half = 0; half <= 1; half++) {
            InputRows r = input_rows(ctx, fmt, half);
            if (r.y || r.a || r.uv || r.yp || r.ap || r.uvp) {
                puts(av_get_pix_fmt_name(fmt));
                break;
            }
        }
    }
}

/* A paletted input has a separate 256-entry table outside its image planes. */
static void public_palette(void)
{
    uint8_t indexes[64 * 8 + 64], dst[50 * 19 * 4 + 64];
    uint32_t palette[256];
    for (int i = 0; i < 256; i++) palette[i] = (uint32_t)i * 0x4e67c6a7U;
    for (size_t i = 0; i < sizeof(indexes); i++) indexes[i] = 69 * i;
    const uint8_t *src[4] = {indexes, (const uint8_t *)palette};
    int ss[4] = {64};
    uint8_t *out[4] = {dst};
    int ds[4] = {50 * 4};
    memset(dst, 0xda, sizeof(dst));
    SwsContext *ctx = sws_getContext(51, 8, AV_PIX_FMT_PAL8, 47, 19, AV_PIX_FMT_RGBA,
                                     SWS_BICUBIC, NULL, NULL, NULL);
    if (!ctx || sws_scale(ctx, src, ss, 0, 8, out, ds) != 19) abort();
    fwrite(dst, sizeof(dst), 1, stdout);
    sws_freeContext(ctx);
}

int main(int argc, char **argv)
{
    static SwsInternal ctx;
    if (argc == 2 && !strcmp(argv[1], "--formats")) {
        formats(&ctx);
        return 0;
    }
    if (argc == 3 && !strcmp(argv[1], "--palette")) {
        if (!atoi(argv[2])) av_force_cpu_flags(0);
        public_palette();
        return 0;
    }
    static Half2FloatTables halves;
    ff_init_half2float_tables(&halves);
    uint32_t matrix[256];
    uint8_t rows[4][1024], outputs[2][256];
    const uint8_t *planes[] = {rows[0], rows[1], rows[2], rows[3]};
    const int rgb[9] = {8414, 16519, 3208, -4857, -9535, 14392, 14392, -12052, -2340};
    for (int i = 0; i < 256; i++)
        matrix[i] = (i * 213991u) ^ (i * 2094963u << 4);
    memcpy(matrix, rgb, sizeof(rgb));
    const int widths[] = {1, 2, 7, 16, 31};
    const int rounding[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (int seed = 0; seed < 4; seed++) {
        if (fesetround(rounding[seed])) abort();
        float_boundaries(&ctx, &halves, seed);
        uint32_t state = seed + 61;
        for (int p = 0; p < 4; p++)
            for (int j = 0; j < 1024; j++) {
                state = 1664525u * state + 1013904223u;
                rows[p][j] = state >> 24;
            }
        for (int fmt = 0; fmt < AV_PIX_FMT_NB; fmt++) {
            const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
            const uint8_t *second = desc && desc->nb_components >= 3 &&
                                    desc->comp[1].plane != desc->comp[2].plane ? rows[2] : rows[1];
            for (int half = 0; half <= 1; half++) {
                InputRows r = input_rows(&ctx, fmt, half);
                for (unsigned wi = 0; wi < sizeof(widths)/sizeof(*widths); wi++) {
                    int w = widths[wi];
                    for (int op = 0; op < 6; op++) {
                        memset(outputs, 0xda, sizeof(outputs));
                        int planes_out = 1;
                        switch (op) {
                        case 0: if (!r.y) continue; r.y(outputs[0], rows[0], rows[0], rows[0], w, matrix, &halves); break;
                        case 1: if (!r.a) continue; r.a(outputs[0], rows[0], rows[0], rows[0], w, matrix, &halves); break;
                        case 2: if (!r.uv) continue; r.uv(outputs[0], outputs[1], rows[0], rows[1], second, w,
                                                       matrix, &halves); planes_out = 2; break;
                        case 3: if (!r.yp) continue; r.yp(outputs[0], planes, w, (int32_t *)matrix, &halves); break;
                        case 4: if (!r.ap) continue; r.ap(outputs[0], planes, w, (int32_t *)matrix, &halves); break;
                        case 5: if (!r.uvp) continue; r.uvp(outputs[0], outputs[1], planes, w,
                                                         (int32_t *)matrix, &halves); planes_out = 2; break;
                        }
                        int samples = (op == 0 && (fmt == AV_PIX_FMT_MONOWHITE || fmt == AV_PIX_FMT_MONOBLACK))
                                      ? ((w + 7) / 8) * 8 + (((w + 7) / 8) & 7) : w;
                        uint32_t record[] = {fmt, half, op, seed, samples, planes_out};
                        fwrite(record, sizeof(record), 1, stdout);
                        for (int p = 0; p < planes_out; p++)
                            fwrite(outputs[p], 2 * samples, 1, stdout);
                    }
                }
            }
        }
    }
    return ferror(stdout);
}
