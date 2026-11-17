/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/mem.h"
#include "libswscale/swscale_internal.h"

static SwsFilterDescriptor d;
static int marker(const uint8_t *p) { return *(const int16_t *)p; }

static void sample(SwsInternal *c, int16_t *dst, int dw, const uint8_t *src,
                   const int16_t *f, const int32_t *pos, int taps)
{
    printf("sample %d %d %d %d %d %d %d %d\n", *dst, marker(src), dw, *f, *pos, taps,
           d.dst->plane[0].sliceH, d.dst->plane[3].sliceH);
}

static void fast(SwsInternal *c, int16_t *dst, int dw, const uint8_t *src, int sw, int inc)
{ printf("fast %d %d %d %d %d\n", *dst, marker(src), dw, sw, inc); }

static void chroma_fast(SwsInternal *c, int16_t *u, int16_t *v, int dw,
                        const uint8_t *su, const uint8_t *sv, int sw, int inc)
{ printf("chroma-fast %d %d %d %d %d %d %d\n", *u, *v, marker(su), marker(sv), dw, sw, inc); }

static void lum_range(int16_t *dst, int w, uint32_t factor, int64_t bias)
{ printf("lum-range %d %d %u %lld\n", *dst, w, factor, (long long)bias); }

static void uv_range(int16_t *u, int16_t *v, int w, uint32_t factor, int64_t bias)
{ printf("chroma-range %d %d %d %u %lld\n", *u, *v, w, factor, (long long)bias); }

static void packed_y(uint8_t *dst, const uint8_t *s, const uint8_t *u, const uint8_t *v,
                     int w, uint32_t *palette, void *opaque)
{ printf("packed %d %d %d %d %d %u\n", marker(dst), marker(s), marker(u), marker(v), w, *palette); }

static void packed_uv(uint8_t *du, uint8_t *dv, const uint8_t *s, const uint8_t *u,
                      const uint8_t *v, int w, uint32_t *palette, void *opaque)
{
    printf("uv %d\n", marker(dv));
    packed_y(du, s, u, v, w, palette, opaque);
}

static void planar_y(uint8_t *dst, const uint8_t *src[4], int w, int32_t *matrix, void *opaque)
{
    printf("planar %d %d %d %d %d %d %d\n", marker(dst), marker(src[0]), marker(src[1]),
           marker(src[2]), marker(src[3]), w, matrix ? (int)matrix[0] : -1);
}

static void planar_uv(uint8_t *du, uint8_t *dv, const uint8_t *src[4], int w, int32_t *m, void *o)
{
    printf("uv %d\n", marker(dv));
    planar_y(du, src, w, m, o);
}

static void trial(int stage, int mode, int alpha, int subsample)
{
    SwsInternal *c = av_mallocz(sizeof(*c));
    SwsSlice s[2] = {0};
    uint8_t *lines[2][4][16];
    int16_t marks[2][4][16];
    uint16_t f = 65520;
    int pos = 7, ret;
    uint32_t pal = 837;
    memset(&d, 0, sizeof(d));
    for (int a = 0; a < 2; a++) {
        s[a].width = a ? 13 : 23;
        s[a].fmt = a && !alpha ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUVA420P;
        s[a].h_chr_sub_sample = a + subsample;
        s[a].v_chr_sub_sample = subsample;
        for (int p = 0; p < 4; p++) {
            s[a].plane[p].sliceY = -2 + (p & 1);
            s[a].plane[p].sliceH = 2 + p;
            s[a].plane[p].available_lines = p + 5;
            s[a].plane[p].line = lines[a][p];
            for (int i = 0; i < 16; i++) {
                marks[a][p][i] = a * 1000 + p * 100 + i;
                lines[a][p][i] = (uint8_t *)&marks[a][p][i];
            }
        }
    }
    c->hyScale = c->hcScale = sample;
    c->hyscale_fast = mode & 1 ? fast : NULL;
    c->hcscale_fast = mode & 1 ? chroma_fast : NULL;
    c->lumConvertRange = mode & 2 ? lum_range : NULL;
    c->chrConvertRange = mode & 2 ? uv_range : NULL;
    c->lumConvertRange_coeff = 435;
    c->chrConvertRange_coeff = 942;
    c->lumConvertRange_offset = -12;
    c->chrConvertRange_offset = -76;
    c->input_rgb2yuv_table[0] = 37;
    c->lumToYV12 = c->alpToYV12 = mode & 1 ? packed_y : NULL;
    c->chrToYV12 = mode & 1 ? packed_uv : NULL;
    c->readLumPlanar = c->readAlpPlanar = mode & 2 ? planar_y : NULL;
    c->readChrPlanar = mode & 2 ? planar_uv : NULL;
    switch (stage) {
    case 0: ret=ff_init_desc_hscale(&d, s, s+1, &f, &pos, 4, 1457); break;
    case 1: ret=ff_init_desc_chscale(&d, s, s+1, &f, &pos, 4, 1457); break;
    case 2: ret=ff_init_desc_fmt_convert(&d, s, s+1, &pal); break;
    case 3: ret=ff_init_desc_cfmt_convert(&d, s, s+1, &pal); break;
    default: ret=ff_init_desc_no_chr(&d, s, s+1); break;
    }
    if (ret < 0) abort();
    printf("case %d %d %d %d %d\n", stage, mode, alpha, subsample, d.alpha);
    for (int n = 0; n <= 2; n += 2) {
        printf("row %d\n", d.process(c, &d, 2, n));
        for (int p = 0; p < 4; p++)
            printf("window %d %d %d\n", p, s[1].plane[p].sliceY, s[1].plane[p].sliceH);
    }
    av_free(d.instance);
    av_free(c);
}

int main(void)
{
    for (int stage = 0; stage < 5; stage++)
        for (int mode = 0; mode < 4; mode++)
            for (int alpha = 0; alpha < 2; alpha++)
                for (int sub = 0; sub < 2; sub++)
                    trial(stage, mode, alpha, sub);
    return 0;
}
