/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if ARCH_PPC && HAVE_ALTIVEC
/* The AltiVec coefficient banks use their native vector ABI. */
void ff_vive_sws_power_filter(SwsInternal *, int, int, int, int32_t [6], int16_t *, int16_t *);

static void swso_power_rgb(SwsInternal *c, int mode, const int16_t **ys, const int16_t **us,
                           const int16_t **vs, const int16_t *lw, int ln, const int16_t *cw, int cn,
                           uint8_t *dst, int w, int yp, int cp)
{
    int kind = swso_rgb_kind(c->opts.dst_format);
    int full = !!(c->opts.flags & SWS_FULL_CHR_H_INT);
    int32_t coeff[] = {c->yuv2rgb_y_offset, c->yuv2rgb_y_coeff, c->yuv2rgb_v2r_coeff,
                       c->yuv2rgb_v2g_coeff, c->yuv2rgb_u2g_coeff, c->yuv2rgb_u2b_coeff};
    size_t bpp = kind < 2 ? 3 : 4, requested = FFALIGN(w, full ? 8 : 16);
    size_t span = swso_row_pixels(dst, requested * bpp + (kind < 2 ? 8 : 0), 1);
    size_t pixels = FFMIN(requested, span / bpp);
    av_assert0(vive_sws_out_rgb_power((uintptr_t)ys, (uintptr_t)us, (uintptr_t)vs,
                                     (const uint8_t *)lw, ln * sizeof(*lw), (const uint8_t *)cw, cn * sizeof(*cw),
                                     (const uint8_t *)coeff, sizeof(coeff), dst, span,
                                     pixels, mode, yp, cp, kind, full, HAVE_BIGENDIAN));
}
static void swso_power_rgb_1(SwsInternal *c, const int16_t *yr, const int16_t *u[2], const int16_t *v[2],
                             const int16_t *ar, uint8_t *dst, int w, int cp, int y)
{
    swso_power_rgb(c, 1, &yr, u, v, NULL, 0, NULL, 0, dst, w, 0, cp);
}
static void swso_power_rgb_2(SwsInternal *c, const int16_t *yr[2], const int16_t *u[2], const int16_t *v[2],
                             const int16_t *a[2], uint8_t *dst, int w, int yp, int cp, int y)
{
    swso_power_rgb(c, 2, yr, u, v, NULL, 0, NULL, 0, dst, w, yp, cp);
}
static void swso_power_rgb_X(SwsInternal *c, const int16_t *lw, const int16_t **yr, int ln,
                             const int16_t *cw, const int16_t **u, const int16_t **v, int cn,
                             const int16_t **ar, uint8_t *dst, int w, int y)
{
    if (c->opts.flags & SWS_FULL_CHR_H_INT) {
        swso_power_rgb(c, 3, yr, u, v, lw, ln, cw, cn, dst, w, 0, 0);
    } else {
        int32_t coeff[6];
        int16_t lc[MAX_FILTER_SIZE], cc[MAX_FILTER_SIZE];
        /* AltiVec stvx clears the low four address bits on every store. */
        dst = swso_power_store_origin(dst);
        int kind = swso_rgb_kind(c->opts.dst_format);
        size_t pixels = swso_row_pixels(dst, FFALIGN(w, 16), kind < 2 ? 3 : 4);
        ff_vive_sws_power_filter(c, ln, cn, y, coeff, lc, cc);
        av_assert0(vive_sws_out_rgb_power((uintptr_t)yr, (uintptr_t)u, (uintptr_t)v,
                       (const uint8_t *)lc, ln * sizeof(*lc), (const uint8_t *)cc, cn * sizeof(*cc),
                       (const uint8_t *)coeff, sizeof(coeff), dst, pixels * (kind < 2 ? 3 : 4),
                       pixels, 4, 0, 0, kind, 0, HAVE_BIGENDIAN));
    }
}

static void ff_vive_sws_rgb_bind_power(SwsInternal *c, yuv2packed1_fn one, yuv2packed2_fn two, yuv2packedX_fn many)
{
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_RGBA: case AV_PIX_FMT_BGRA: case AV_PIX_FMT_ARGB:
    case AV_PIX_FMT_ABGR: case AV_PIX_FMT_RGB24: case AV_PIX_FMT_BGR24:
        if (one && one != c->yuv2packed1) c->yuv2packed1 = swso_power_rgb_1;
        if (two && two != c->yuv2packed2) c->yuv2packed2 = swso_power_rgb_2;
        if (many && many != c->yuv2packedX) c->yuv2packedX = swso_power_rgb_X;
        break;
    default:
        break;
    }
}
#endif
