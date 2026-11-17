/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if ARCH_X86
static void swso_rgb_eighths(SwsInternal *c, int mode, const int16_t **ys,
                             const int16_t **us, const int16_t **vs, const int16_t **as,
                             const int16_t *lw, int ln, const int16_t *cw, int cn,
                             uint8_t *dst, int width, int yp, int cp)
{
    int kind = swso_rgb_kind(c->opts.dst_format);
    size_t bytes = kind >= 6 ? 2 : kind == 1 ? 3 : 4;
    size_t pixels = swso_row_pixels(dst, FFALIGN(width, 8), bytes);
    av_assert0(vive_sws_out_rgb_eighths((uintptr_t)ys, (uintptr_t)us, (uintptr_t)vs, (uintptr_t)as,
                    (const uint8_t *)lw, ln * sizeof(*lw), (const uint8_t *)cw, cn * sizeof(*cw),
                    dst, pixels * bytes, pixels, mode, yp, cp, kind, CONFIG_SWSCALE_ALPHA && c->needAlpha,
                    c->yOffset, c->yCoeff, c->vrCoeff, c->ubCoeff, c->ugCoeff, c->vgCoeff,
                    c->redDither, c->greenDither, c->blueDither));
}

static void swso_rgb_eighths_1(SwsInternal *c, const int16_t *yr, const int16_t *u[2],
                               const int16_t *v[2], const int16_t *ar, uint8_t *dst,
                               int w, int cp, int y)
{
    swso_rgb_eighths(c, 1, &yr, u, v, &ar, NULL, 0, NULL, 0, dst, w, 0, cp);
}
static void swso_rgb_eighths_2(SwsInternal *c, const int16_t *yr[2], const int16_t *u[2],
                               const int16_t *v[2], const int16_t *ar[2], uint8_t *dst,
                               int w, int yp, int cp, int y)
{
    swso_rgb_eighths(c, 2, yr, u, v, ar, NULL, 0, NULL, 0, dst, w, yp, cp);
}
static void swso_rgb_eighths_X(SwsInternal *c, const int16_t *lw, const int16_t **yr, int ln,
                               const int16_t *cw, const int16_t **u, const int16_t **v, int cn,
                               const int16_t **ar, uint8_t *dst, int w, int y)
{
    int mode = c->opts.flags & SWS_ACCURATE_RND ? 3 : 0;
    swso_rgb_eighths(c, mode, yr, u, v, ar, lw, ln, cw, cn, dst, w, 0, 0);
}

static void ff_vive_sws_rgb_bind_x86(SwsInternal *c, yuv2packed1_fn one,
                                     yuv2packed2_fn two, yuv2packedX_fn many)
{
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_RGB32: case AV_PIX_FMT_BGR32: case AV_PIX_FMT_BGR24:
    case AV_PIX_FMT_RGB555: case AV_PIX_FMT_RGB565:
        if (one && one != c->yuv2packed1) c->yuv2packed1 = swso_rgb_eighths_1;
        if (two && two != c->yuv2packed2) c->yuv2packed2 = swso_rgb_eighths_2;
        if (many && many != c->yuv2packedX) c->yuv2packedX = swso_rgb_eighths_X;
        break;
    default:
        break;
    }
}
#endif
