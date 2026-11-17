/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if ARCH_LOONGARCH
#include "libavutil/cpu.h"
static enum AVPixelFormat swso_loong_layout(enum AVPixelFormat fmt)
{
    switch (fmt) {
    case AV_PIX_FMT_RGB565LE: case AV_PIX_FMT_RGB565BE: case AV_PIX_FMT_BGR565LE: case AV_PIX_FMT_BGR565BE: return AV_PIX_FMT_RGB565;
    case AV_PIX_FMT_RGB555LE: case AV_PIX_FMT_RGB555BE: case AV_PIX_FMT_BGR555LE: case AV_PIX_FMT_BGR555BE: return AV_PIX_FMT_RGB555;
    case AV_PIX_FMT_RGB444LE: case AV_PIX_FMT_RGB444BE: case AV_PIX_FMT_BGR444LE: case AV_PIX_FMT_BGR444BE: return AV_PIX_FMT_RGB444;
    default: return fmt;
    }
}

static void swso_loong_rgb_1(SwsInternal *c, const int16_t *yr, const int16_t *u[2],
                             const int16_t *v[2], const int16_t *ar, uint8_t *dst, int w, int cp, int y)
{
    int full = !!(c->opts.flags & SWS_FULL_CHR_H_INT);
    int group = HAVE_LASX && (av_get_cpu_flags() & AV_CPU_FLAG_LASX) ? 16 : 8;
    swso_packed_rgb(c, full, group, &yr, u, v, &ar, NULL, 0, NULL, 0, dst, w, 0, cp, y,
                    swso_loong_layout(c->opts.dst_format), full && CONFIG_SWSCALE_ALPHA && c->needAlpha);
}

static void swso_loong_rgb_2(SwsInternal *c, const int16_t *yr[2], const int16_t *u[2],
                             const int16_t *v[2], const int16_t *a[2], uint8_t *dst, int w, int yp, int cp, int y)
{
    int full = !!(c->opts.flags & SWS_FULL_CHR_H_INT);
    swso_packed_rgb(c, full, 10, yr, u, v, a, NULL, 0, NULL, 0, dst, w, yp, cp, y,
                    swso_loong_layout(c->opts.dst_format), full && CONFIG_SWSCALE_ALPHA && c->needAlpha);
}

static void swso_loong_rgb_X(SwsInternal *c, const int16_t *lw, const int16_t **yr, int ln,
                             const int16_t *cw, const int16_t **u, const int16_t **v, int cn,
                             const int16_t **a, uint8_t *dst, int w, int y)
{
    int full = !!(c->opts.flags & SWS_FULL_CHR_H_INT);
    swso_packed_rgb(c, full, 11, yr, u, v, a, lw, ln, cw, cn, dst, w, 0, 0, y,
                    swso_loong_layout(c->opts.dst_format), full && CONFIG_SWSCALE_ALPHA && c->needAlpha);
}
static void ff_vive_sws_rgb_bind_loong(SwsInternal *c, yuv2packed1_fn one, yuv2packed2_fn two, yuv2packedX_fn many)
{
    enum AVPixelFormat fmt = swso_loong_layout(c->opts.dst_format);
    switch (fmt) {
    case AV_PIX_FMT_RGB24: case AV_PIX_FMT_BGR24: case AV_PIX_FMT_RGBA: case AV_PIX_FMT_BGRA:
    case AV_PIX_FMT_ARGB: case AV_PIX_FMT_ABGR: case AV_PIX_FMT_RGB565: case AV_PIX_FMT_RGB555:
    case AV_PIX_FMT_RGB444: case AV_PIX_FMT_RGB4: case AV_PIX_FMT_BGR4: case AV_PIX_FMT_RGB4_BYTE:
    case AV_PIX_FMT_BGR4_BYTE: case AV_PIX_FMT_RGB8: case AV_PIX_FMT_BGR8:
        if (one && one != c->yuv2packed1) c->yuv2packed1 = swso_loong_rgb_1;
        if (two && two != c->yuv2packed2) c->yuv2packed2 = swso_loong_rgb_2;
        if (many && many != c->yuv2packedX) c->yuv2packedX = swso_loong_rgb_X;
        break;
    default: break;
    }
}
#endif
