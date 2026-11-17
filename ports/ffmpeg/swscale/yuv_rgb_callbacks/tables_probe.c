/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare initialized table data and native pointers as allocation-relative byte offsets. */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/intreadwrite.h"
#include "libswscale/swscale_internal.h"

static char scenario[96];

static void field(const char *name, const void *data, size_t size)
{
    printf("%s %s %zu\n", scenario, name, size);
    if (fwrite(data, 1, size, stdout) != size) exit(1);
}

static void coefficients(SwsInternal *c)
{
    const uint64_t packed[] = { c->uOffset, c->vOffset, c->yCoeff, c->vrCoeff, c->ubCoeff,
                                c->ugCoeff, c->vgCoeff, c->yOffset };
    const int16_t lanes[] = { c->yuv2rgb_y_coeff, c->yuv2rgb_y_offset, c->yuv2rgb_v2r_coeff,
                              c->yuv2rgb_u2b_coeff, c->yuv2rgb_u2g_coeff, c->yuv2rgb_v2g_coeff };
    field("packed", packed, sizeof(packed));
    field("lanes", lanes, sizeof(lanes));
}

static void points(const char *name, uint8_t *const *table, uintptr_t base)
{
    uint64_t offsets[256 + 2 * YUVRGB_TABLE_HEADROOM];
    for (size_t i = 0; i < sizeof(offsets) / sizeof(*offsets); i++)
        offsets[i] = (uintptr_t)table[i] - base;
    field(name, offsets, sizeof(offsets));
}

static void table_state(SwsInternal *c, int depth, int registered)
{
    const size_t plane = 1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM;
    const uint8_t *data = c->yuvTable;
    /* The low-bit dither tables initialize a different interval in each plane. */
    switch (depth) {
    case 1: field("mono", data + 110, plane - 110); break;
    case 4: case 132: case 8: {
        const size_t count = plane - (depth == 8 ? 38 : 110);
        field("red", data + (depth == 8 ? 16 : 110), count);
        field("green", data + plane + (depth == 8 ? 16 : 37), count);
        field("blue", data + 2 * plane + (depth == 8 ? 37 : 110), count);
        break;
    }
    case 12: case 15: case 16: field("table16", data, 6 * plane); break;
    case 24: case 48: field("table8", data, plane); break;
    default: field("table32", data, 12 * plane); break;
    }
    points("green-U", c->table_gU, (uintptr_t)data);
    field("green-V", c->table_gV, sizeof(c->table_gV));
    if (depth != 1) {
        points("red-V", c->table_rV, (uintptr_t)data);
        points("blue-U", c->table_bU, (uintptr_t)data);
    }
    if (c->opts.src_format == AV_PIX_FMT_YUV420P && (c->opts.dst_format == AV_PIX_FMT_RGB24 ||
        c->opts.dst_format == AV_PIX_FMT_BGR24 || c->opts.dst_format == AV_PIX_FMT_RGBA ||
        c->opts.dst_format == AV_PIX_FMT_BGRA)) {
        uint8_t compact[4096];
        if (registered) {
            field("compact", data + (depth == 32 ? 12 * plane : plane), sizeof(compact));
        } else {
            for (size_t i = 0; i < 256; i++) {
                size_t j = YUVRGB_TABLE_HEADROOM + i;
                uint32_t red = (uintptr_t)c->table_rV[j] - (uintptr_t)data;
                uint32_t blue = (uintptr_t)c->table_bU[j] - (uintptr_t)data;
                uint32_t green = (uintptr_t)c->table_gU[j] - (uintptr_t)data;
                AV_WL64(compact + 8 * i, (uint64_t)blue << 32 | green);
                AV_WL64(compact + 2048 + 8 * i, (uint64_t)(uint32_t)c->table_gV[j] << 32 | red);
            }
            field("compact", compact, sizeof(compact));
        }
    }
}

int main(int argc, char **argv)
{
    int registered = argc == 2 && !strcmp(argv[1], "registered");
    static const struct { int depth; enum AVPixelFormat format; } layouts[] = {
        {1, AV_PIX_FMT_MONOBLACK}, {4, AV_PIX_FMT_RGB4}, {4, AV_PIX_FMT_BGR4},
        {132, AV_PIX_FMT_RGB4_BYTE}, {132, AV_PIX_FMT_BGR4_BYTE}, {8, AV_PIX_FMT_RGB8}, {8, AV_PIX_FMT_BGR8},
        {12, AV_PIX_FMT_RGB444LE}, {12, AV_PIX_FMT_BGR444BE}, {15, AV_PIX_FMT_RGB555BE}, {15, AV_PIX_FMT_BGR555LE},
        {16, AV_PIX_FMT_BGR565BE}, {16, AV_PIX_FMT_RGB565LE}, {24, AV_PIX_FMT_RGB24}, {24, AV_PIX_FMT_BGR24},
        {24, AV_PIX_FMT_GBRP}, {48, AV_PIX_FMT_RGB48BE}, {48, AV_PIX_FMT_BGR48LE},
        {30, AV_PIX_FMT_X2RGB10BE}, {30, AV_PIX_FMT_X2BGR10LE}, {32, AV_PIX_FMT_RGBA}, {32, AV_PIX_FMT_ARGB},
        {32, AV_PIX_FMT_BGRA}, {32, AV_PIX_FMT_ABGR}, {64, AV_PIX_FMT_RGBA64BE}, {64, AV_PIX_FMT_BGRA64LE},
    };
    static const struct { int matrix, brightness, contrast, saturation; } controls[] = {
        {5, 0, 65536, 65536}, {1, 1409, 59000, 71000}, {9, -799, 65000, 72000}, {7, 32513, 130000, 89000},
        {4, -997, 93700, -80000}, {2, -341, 0, 75000}, {5, 312, -2300, 51000}, {-1, 3331, 65500, 68815},
    };
    static const int selectors[] = {INT_MIN, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, INT_MAX};
    SwsInternal *c = av_mallocz(sizeof(*c));
    if (!c) return 1;
    av_log_set_level(AV_LOG_QUIET);
    for (size_t i = 0; i < sizeof(selectors) / sizeof(*selectors); i++) {
        const int *row = sws_getCoefficients(selectors[i]);
        uint64_t slot = ((uintptr_t)row - (uintptr_t)ff_yuv2rgb_coeffs) / sizeof(ff_yuv2rgb_coeffs[0]);
        snprintf(scenario, sizeof(scenario), "selector/%d", selectors[i]);
        field("slot", &slot, sizeof(slot)); field("coefficients", row, 4 * sizeof(*row));
    }
    for (size_t f = 0; f < sizeof(layouts) / sizeof(*layouts); f++)
        for (size_t k = 0; k < sizeof(controls) / sizeof(*controls); k++)
            for (int full = 0; full <= 1; full++)
                for (int alpha = 0; alpha <= 1; alpha++) {
                    int matrix[4];
                    if (controls[k].matrix >= 0)
                        memcpy(matrix, sws_getCoefficients(controls[k].matrix), sizeof(matrix));
                    else {
                        const int custom[] = {85991, -95217, -7811, 20443};
                        memcpy(matrix, custom, sizeof(matrix));
                    }
                    c->opts.dst_format = layouts[f].format; c->dstFormatBpp = layouts[f].depth;
                    c->opts.src_format = alpha ? AV_PIX_FMT_YUVA420P : AV_PIX_FMT_YUV420P;
                    snprintf(scenario, sizeof(scenario), "table/%d/%d/%zu/%d/%d",
                             c->dstFormatBpp, c->opts.dst_format, k, full, alpha);
                    if (ff_yuv2rgb_c_init_tables(c, matrix, full, controls[k].brightness,
                                                controls[k].contrast, controls[k].saturation) < 0 || !c->yuvTable)
                        return 2;
                    coefficients(c); table_state(c, layouts[f].depth, registered);
                }
    const int *matrix = sws_getCoefficients(1);
    for (int denial = 0; denial <= 1; denial++) {
        c->opts.dst_format = AV_PIX_FMT_RGBA; c->dstFormatBpp = 32;
        if (ff_yuv2rgb_c_init_tables(c, matrix, 1, 0, 65536, 65536) < 0) return 3;
        if (denial) av_max_alloc(1);
        else c->dstFormatBpp = 11;
        int rc = ff_yuv2rgb_c_init_tables(c, matrix, 0, 570, 63000, 67000);
        if (rc != (denial ? AVERROR(ENOMEM) : AVERROR(EINVAL)) || c->yuvTable) return 4;
        snprintf(scenario, sizeof(scenario), "error/%d", denial);
        field("status", &rc, sizeof(rc)); coefficients(c);
    }
    av_free(c);
    return fflush(stdout) == EOF;
}
