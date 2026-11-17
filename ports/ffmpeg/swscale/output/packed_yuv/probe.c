/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

enum { PLANES = 4, TAPS = 5, SAMPLES = 48 };
typedef struct RowInputs {
    int16_t narrow[PLANES][TAPS][SAMPLES];
    int32_t wide[PLANES][TAPS][SAMPLES];
    const int16_t *p[PLANES][TAPS];
    int errors[SAMPLES + 4];
    uint8_t output[8 * SAMPLES + 32];
} RowInputs;

static uint32_t sample(uint32_t *state)
{
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static void prepare(RowInputs *rows, int wide, unsigned variant, uint32_t seed)
{
    for (int p = 0; p < PLANES; p++)
        for (int j = 0; j < TAPS; j++) {
            for (int x = 0; x < SAMPLES; x++) {
                uint32_t r = sample(&seed);
                rows->narrow[p][j][x] = (int16_t)(r >> 16);
                rows->wide[p][j][x] = variant & 1 ? (int32_t)r : (int32_t)(r >> 12) - 65535;
            }
            rows->p[p][j] = wide ? (const int16_t *)rows->wide[p][j] : rows->narrow[p][j];
        }
    for (size_t i = 0; i < sizeof(rows->errors)/sizeof(*rows->errors); i++)
        rows->errors[i] = (int)(sample(&seed) & 511) - 255;
    memset(rows->output, 0xad, sizeof(rows->output));
}

static void run(enum AVPixelFormat fmt, int mode, int width, int alpha, int dither,
                int phase, int row, unsigned variant, uint32_t seed)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    RowInputs inputs;
    prepare(&inputs, desc->comp[0].depth == 16, variant, seed);
    SwsInternal c = {0};
    c.opts.dst_format = fmt;
    c.opts.dither = dither ? SWS_DITHER_ED : SWS_DITHER_BAYER;
    c.dstBpc = desc->comp[0].depth;
    c.needAlpha = alpha != 0;
    c.dither_error[0] = inputs.errors;
    yuv2planar1_fn plane1 = NULL;
    yuv2planarX_fn planex = NULL;
    yuv2interleavedX_fn interleaved = NULL;
    yuv2packed1_fn one = NULL;
    yuv2packed2_fn two = NULL;
    yuv2packedX_fn many = NULL;
    yuv2anyX_fn any = NULL;
    ff_sws_init_output_funcs(&c, &plane1, &planex, &interleaved, &one, &two, &many, &any);
    const int16_t **y = inputs.p[0], **u = inputs.p[1], **v = inputs.p[2];
    const int16_t **a = alpha ? inputs.p[3] : NULL;
    if (alpha == 2 && mode == 2) inputs.p[3][1] = NULL;
    uint8_t *dst = inputs.output + 16;
    static const int16_t lweights[][TAPS] = {
        {4096}, {-573, 1322, 3347}, {313, -1021, 709, 2557, 1538},
        {INT16_MIN, INT16_MAX, 1, -211, 4307}
    };
    static const int16_t cweights[][TAPS] = {
        {4096}, {4001, 95}, {-877, 3096, 1997, -120}, {INT16_MAX, INT16_MIN, 4097}
    };
    static const unsigned lt[] = {1, 3, 5, 5}, ct[] = {1, 2, 4, 3};
    unsigned f = variant % 4;
    if (mode == 0) {
        if (!many) abort();
        many(&c, lweights[f], y, lt[f], cweights[f], u, v, ct[f], a, dst, width, row);
    } else if (mode == 1) {
        if (!one) abort();
        one(&c, y[0], u, v, a ? a[0] : NULL, dst, width, phase, row);
    } else {
        if (!two) abort();
        two(&c, y, u, v, a, dst, width, 4096 - phase, phase, row);
    }
    fwrite(inputs.output, sizeof(inputs.output), 1, stdout);
    fwrite(inputs.errors, sizeof(inputs.errors), 1, stdout);
}

int main(void)
{
    char name[48];
    int mode, width, alpha, dither, phase, row;
    unsigned variant, seed;
    while (scanf("%47s%d%d%d%d%d%d%u%u", name, &mode, &width, &alpha, &dither,
                 &phase, &row, &variant, &seed) == 9)
        run(av_get_pix_fmt(name), mode, width, alpha, dither, phase, row, variant, seed);
    return ferror(stdout);
}
