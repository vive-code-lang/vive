/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe which ordinary libswscale callback runs, including the actual line
 * origins, coefficient row, alpha and dither arguments supplied to it. */
#include <stdio.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libswscale/swscale_internal.h"

static int dst_id(const uint8_t *p) { return ((const int16_t *)p)[0]; }
static int alpha_id(const int16_t **a) { return a ? a[0][0] : -1; }

static void plane1(const int16_t *s, uint8_t *d, int w, const uint8_t *dither, int phase)
{ printf("plane1 %d %d %d %d %d\n", *s, dst_id(d), w, dither[0], phase); }

static void planeX(const int16_t *f, int n, const int16_t **s, uint8_t *d, int w, const uint8_t *di, int phase)
{ printf("planeX %d %d %d %d %d %d %d\n", f[0], n, s[0][0], dst_id(d), w, di[0], phase); }

static void nv(enum AVPixelFormat fmt, const uint8_t *di, const int16_t *f, int n,
               const int16_t **u, const int16_t **v, uint8_t *d, int w)
{ printf("interleaved %d %d %d %d %d %d %d %d\n", fmt, di[0], f[0], n, u[0][0], v[0][0], dst_id(d), w); }

static void p1(SwsInternal *c, const int16_t *s, const int16_t **u, const int16_t **v,
               const int16_t *a, uint8_t *d, int w, int cw, int y)
{ printf("packed1 %d %d %d %d %d %d %d %d\n", *s, u[0][0], v[0][0], a ? *a : -1, dst_id(d), w, cw, y); }

static void p2(SwsInternal *c, const int16_t **s, const int16_t **u, const int16_t **v,
               const int16_t **a, uint8_t *d, int w, int yw, int cw, int y)
{ printf("packed2 %d %d %d %d %d %d %d %d %d\n", s[0][0], u[0][0], v[0][0], alpha_id(a), dst_id(d), w, yw, cw, y); }

static void px(SwsInternal *c, const int16_t *fy, const int16_t **s, int ny, const int16_t *fc,
               const int16_t **u, const int16_t **v, int nc, const int16_t **a, uint8_t *d, int w, int y)
{ printf("packedX %d %d %d %d %d %d %d %d %d %d %d\n", fy[0], fc[0], s[0][0], u[0][0], v[0][0], alpha_id(a), dst_id(d), ny, nc, w, y); }

static void any(SwsInternal *c, const int16_t *fy, const int16_t **s, int ny, const int16_t *fc,
                const int16_t **u, const int16_t **v, int nc, const int16_t **a, uint8_t **d, int w, int y)
{
    printf("planes %d %d %d\n", dst_id(d[1]), dst_id(d[2]), d[3] ? dst_id(d[3]) : -1);
    px(c, fy, s, ny, fc, u, v, nc, a, d[0], w, y);
}

static void run(enum AVPixelFormat format, int yl, int cl, int variant, int alpha, int mmx)
{
    SwsInternal *c = av_mallocz(sizeof(*c));
    SwsFilterDescriptor d[3] = {0};
    SwsSlice slice[2] = {0};
    uint8_t *lines[2][4][16];
    int16_t marks[2][4][16], weights[2][64];
    int pos[2][16];
    static const uint8_t dither[2][8] = {{17}, {94}};
    int planar = isPlanarYUV(format) || (isGray(format) && !isALPHA(format));
    int count = 1 + (planar && !isGray(format));
    c->opts.dst_format = format;
    c->numDesc = count + 1;
    c->is_internal_gamma = 1;
    c->desc = d;
    c->needAlpha = alpha;
    c->use_mmx_vfilter = mmx;
    c->uv_offx2 = 34;
    c->vLumFilterSize = yl;
    c->vChrFilterSize = cl;
    c->vLumFilter = weights[0];
    c->vChrFilter = weights[1];
    c->vLumFilterPos = pos[0];
    c->vChrFilterPos = pos[1];
    c->lumDither8 = dither[0];
    c->chrDither8 = dither[1];
    c->lumMmxFilter[0] = 110;
    c->alpMmxFilter[0] = 120;
    c->chrMmxFilter[0] = 130;
    c->yuv2plane1 = plane1;
    c->yuv2planeX = planeX;
    c->yuv2nv12cX = format == AV_PIX_FMT_NV12 ? nv : NULL;
    c->yuv2packed1 = format == AV_PIX_FMT_RGBA ? p1 : NULL;
    c->yuv2packed2 = format == AV_PIX_FMT_RGBA ? p2 : NULL;
    c->yuv2packedX = format == AV_PIX_FMT_RGBA ? px : NULL;
    c->yuv2anyX = any;
    for (int a = 0; a < 2; a++) {
        int taps = a ? cl : yl;
        for (int i = 0; i < 16; i++) {
            pos[a][i] = (i + 3 * a) % 7 - 3;
            for (int k = 0; k < taps; k++)
                weights[a][i * taps + k] = k == 0 ? 1600 + i + a : 2496 - i - a;
            if (taps == 2 && variant == a + 1)
                weights[a][i * taps] = -7;
        }
        slice[a].width = 11;
        slice[a].h_chr_sub_sample = slice[a].v_chr_sub_sample = 1;
        for (int p = 0; p < 4; p++) {
            slice[a].plane[p].sliceY = -4 - (p & 1);
            slice[a].plane[p].line = lines[a][p];
            for (int i = 0; i < 16; i++) {
                marks[a][p][i] = a * 1000 + p * 100 + i;
                lines[a][p][i] = (uint8_t *)&marks[a][p][i];
            }
        }
    }
    printf("case %d %d %d %d %d %d\n", format, yl, cl, variant, alpha, mmx);
    if (ff_init_vscale(c, d, &slice[0], &slice[1]) < 0) abort();
    for (int y = 1; y <= 3; y++) {
        for (int i = 0; i < count; i++) {
            int n = d[i].process(c, &d[i], y, 1);
            printf("row %d %d %d %d %d %d\n", i, y, n, c->warned_unuseable_bilinear,
                   c->lumMmxFilter[2], c->chrMmxFilter[2]);
        }
    }
    for (int i = 0; i < count; i++) av_free(d[i].instance);
    av_free(c);
}

int main(void)
{
    const enum AVPixelFormat fmt[] = {AV_PIX_FMT_YUVA420P, AV_PIX_FMT_GRAY8, AV_PIX_FMT_NV12,
                                      AV_PIX_FMT_RGBA, AV_PIX_FMT_GBRAP};
    const int taps[][2] = {{1, 1}, {1, 2}, {2, 2}, {3, 4}};
    av_log_set_level(AV_LOG_QUIET);
    for (int f = 0; f < FF_ARRAY_ELEMS(fmt); f++)
        for (int t = 0; t < FF_ARRAY_ELEMS(taps); t++)
            for (int v = 0; v < 3; v++)
                for (int a = 0; a < 2; a++)
                    for (int m = 0; m < 2; m++)
                        run(fmt[f], taps[t][0], taps[t][1], v, a, m);
    return 0;
}
