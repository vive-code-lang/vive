/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_packed_rgb.h>

/* Lookup entries already contain the wire arrangement of RGB/BGR words.
 * The matrix writer instead uses the byte order of the requested layout. */
static int swso_rgb_kind(enum AVPixelFormat target)
{
    switch (target) {
    case AV_PIX_FMT_RGB24: return 0;
    case AV_PIX_FMT_BGR24: return 1;
    case AV_PIX_FMT_RGBA: return 2;
    case AV_PIX_FMT_BGRA: return 3;
    case AV_PIX_FMT_ARGB: return 4;
    case AV_PIX_FMT_ABGR: return 5;
    case AV_PIX_FMT_RGB565: case AV_PIX_FMT_BGR565: return 6;
    case AV_PIX_FMT_RGB555: case AV_PIX_FMT_BGR555: return 7;
    case AV_PIX_FMT_RGB444: case AV_PIX_FMT_BGR444: return 8;
    case AV_PIX_FMT_RGB8: return 9;
    case AV_PIX_FMT_BGR8: return 10;
    case AV_PIX_FMT_RGB4_BYTE: return 11;
    case AV_PIX_FMT_BGR4_BYTE: return 12;
    case AV_PIX_FMT_RGB4: return 13;
    case AV_PIX_FMT_BGR4: return 14;
    case AV_PIX_FMT_X2RGB10LE: case AV_PIX_FMT_X2RGB10BE: return 15;
    case AV_PIX_FMT_X2BGR10LE: case AV_PIX_FMT_X2BGR10BE: return 16;
    default: av_unreachable("unhandled packed RGB callback");
    }
}

static void swso_packed_rgb(SwsInternal *c, int full, int mode, const int16_t **ys,
                            const int16_t **us, const int16_t **vs, const int16_t **as,
                            const int16_t *lw, int ln, const int16_t *cw, int cn, uint8_t *dst,
                            int width, int yp, int cp, int y, enum AVPixelFormat fmt, int alpha)
{
    int kind = swso_rgb_kind(fmt);
    int bytes = kind < 2 ? 3 : kind <= 5 || kind >= 15 ? 4 : kind <= 8 ? 2 : 1;
    size_t pixels = full ? (size_t)width : ((size_t)width + 1) & ~(size_t)1;
    size_t span = kind == 13 || kind == 14 ? pixels / 2 : swso_row_pixels(dst, pixels, bytes) * bytes;
    if (full) {
        int32_t coeff[] = {c->yuv2rgb_y_offset, c->yuv2rgb_y_coeff,
                           c->yuv2rgb_v2r_coeff, c->yuv2rgb_v2g_coeff,
                           c->yuv2rgb_u2g_coeff, c->yuv2rgb_u2b_coeff};
        size_t errors = ((size_t)width + 2) * sizeof(int);
        av_assert0(vive_sws_out_rgb_full((uintptr_t)ys, (uintptr_t)us, (uintptr_t)vs, (uintptr_t)as,
                                        (const uint8_t *)lw, ln * sizeof(*lw), (const uint8_t *)cw, cn * sizeof(*cw),
                                        (const uint8_t *)coeff, sizeof(coeff), dst, span,
                                        (uint8_t *)c->dither_error[0], errors, (uint8_t *)c->dither_error[1], errors,
                                        (uint8_t *)c->dither_error[2], errors, width, mode, yp, cp, y, kind,
                                        alpha, c->opts.dither, HAVE_BIGENDIAN));
    } else {
        const size_t plane = 1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM;
        size_t table_bytes = kind < 2 ? plane : plane * 3 * bytes;
        av_assert0(vive_sws_out_rgb_lookup((uintptr_t)ys, (uintptr_t)us, (uintptr_t)vs, (uintptr_t)as,
                                          (const uint8_t *)lw, ln * sizeof(*lw), (const uint8_t *)cw, cn * sizeof(*cw),
                                          (const uint8_t *)c->table_rV, sizeof(c->table_rV),
                                          (const uint8_t *)c->table_gU, sizeof(c->table_gU),
                                          (const uint8_t *)c->table_gV, sizeof(c->table_gV),
                                          (const uint8_t *)c->table_bU, sizeof(c->table_bU),
                                          c->yuvTable, table_bytes, dst, span, width, mode, yp, cp, y, kind, alpha,
                                          (uintptr_t)c->yuvTable, sizeof(void *) == 8, HAVE_BIGENDIAN));
    }
}

/* The one-line ABI passes luma and alpha as direct rows. Present those
 * two as one-entry row tables, preserving the original chroma pointers. */
#define SWSO_RGB_CALLBACKS(name, full) \
static void name##_1_c_template(SwsInternal *c, const int16_t *yrow, const int16_t *u[2], \
    const int16_t *v[2], const int16_t *arow, uint8_t *dst, int w, int cp, int y, \
    enum AVPixelFormat fmt, int alpha) \
{ swso_packed_rgb(c, full, 1, &yrow, u, v, &arow, NULL, 0, NULL, 0, dst, w, 0, cp, y, fmt, alpha); } \
static void name##_2_c_template(SwsInternal *c, const int16_t *ys[2], const int16_t *u[2], \
    const int16_t *v[2], const int16_t *a[2], uint8_t *dst, int w, int yp, int cp, int y, \
    enum AVPixelFormat fmt, int alpha) \
{ swso_packed_rgb(c, full, 2, ys, u, v, a, NULL, 0, NULL, 0, dst, w, yp, cp, y, fmt, alpha); } \
static void name##_X_c_template(SwsInternal *c, const int16_t *lw, const int16_t **ys, int ln, \
    const int16_t *cw, const int16_t **u, const int16_t **v, int cn, const int16_t **a, \
    uint8_t *dst, int w, int y, enum AVPixelFormat fmt, int alpha) \
{ swso_packed_rgb(c, full, 3, ys, u, v, a, lw, ln, cw, cn, dst, w, 0, 0, y, fmt, alpha); }
SWSO_RGB_CALLBACKS(yuv2rgb, 0)
SWSO_RGB_CALLBACKS(yuv2rgb_full, 1)
#undef SWSO_RGB_CALLBACKS

#include <swscale_packed_rgb_x86.h>
#include <swscale_packed_rgb_power.h>
#include <swscale_packed_rgb_loong.h>
