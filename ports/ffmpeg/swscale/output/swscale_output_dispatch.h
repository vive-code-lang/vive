/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's byte-plane kernels fill whole groups in their private rows;
 * its last two rows select the exact-width callbacks. */
#if ARCH_AARCH64
#include <swscale_output_arm.h>
static void swso_byte_group_single(const int16_t *src, uint8_t *dst, int width,
                                   const uint8_t *dither, int phase)
{
    size_t count = swso_row_pixels(dst, FFALIGN(width, 8), 1);
    av_assert0(vive_sws_out_plane_single((const uint8_t *)src, count * sizeof(*src), dither, 8,
                                        dst, count, count, 8, 0, HAVE_BIGENDIAN, phase, 1, 0));
}
#endif

#if ARCH_ARM || ARCH_AARCH64
static void swso_byte_group_many(const int16_t *filter, int taps, const int16_t **src,
                                 uint8_t *dst, int width, const uint8_t *dither, int phase)
{
    swso_filter(filter, taps, src, dst, swso_row_pixels(dst, FFALIGN(width, 8), 1), 8, 0, 0, 1, dither, phase);
}
#endif

#if ARCH_X86
#include <swscale_output_x86_bind.h>
#include <swso_high_gbr_bind.h>
#endif

#if ARCH_PPC && HAVE_ALTIVEC
#include <swscale_power_planes.h>
#endif

void ff_vive_sws_output_bind(SwsInternal *c)
{
#if ARCH_AARCH64 || ARCH_X86 || (ARCH_PPC && HAVE_ALTIVEC)
    yuv2planar1_fn native_one = c->yuv2plane1;
#endif
#if ARCH_ARM || ARCH_AARCH64 || ARCH_X86 || (ARCH_PPC && HAVE_ALTIVEC)
    yuv2planarX_fn native_many = c->yuv2planeX;
#endif
#if ARCH_X86
    yuv2interleavedX_fn native_nv = c->yuv2nv12cX;
    yuv2anyX_fn native_any = c->yuv2anyX;
#endif
#if ARCH_X86 || ARCH_LOONGARCH || (ARCH_PPC && HAVE_ALTIVEC)
    yuv2packed1_fn native_packed1 = c->yuv2packed1;
    yuv2packed2_fn native_packed2 = c->yuv2packed2;
    yuv2packedX_fn native_packedx = c->yuv2packedX;
#endif
    c->yuv2nv12cX = NULL;
    c->yuv2packed1 = NULL;
    c->yuv2packed2 = NULL;
    c->yuv2packedX = NULL;
    c->yuv2anyX = NULL;
    ff_sws_init_output_funcs(c, &c->yuv2plane1, &c->yuv2planeX, &c->yuv2nv12cX,
                            &c->yuv2packed1, &c->yuv2packed2, &c->yuv2packedX, &c->yuv2anyX);
#if ARCH_AARCH64
    if (isNBPS(c->opts.dst_format) && !isSemiPlanarYUV(c->opts.dst_format) && !isDataInHighBits(c->opts.dst_format) &&
        native_many != c->yuv2planeX)
        c->yuv2planeX = swso_high_neon_writer(c->opts.dst_format);
    if (c->dstBpc == 8 && native_one != c->yuv2plane1)
        c->yuv2plane1 = swso_byte_group_single;
#endif
#if ARCH_ARM || ARCH_AARCH64
    if (c->dstBpc == 8 && native_many != c->yuv2planeX)
        c->yuv2planeX = swso_byte_group_many;
#elif ARCH_X86
    ff_vive_sws_output_x86_bind(c, native_one, native_many, native_nv,
                               native_packed1, native_packed2, native_packedx);
    ff_vive_sws_rgb_bind_x86(c, native_packed1, native_packed2, native_packedx);
    ff_vive_sws_bind_high_gbr(c, native_any);
#elif ARCH_PPC && HAVE_ALTIVEC
    swso_bind_power_planes(c, native_one, native_many);
    swso_bind_power_yuv(c, native_packed1, native_packed2, native_packedx);
    ff_vive_sws_rgb_bind_power(c, native_packed1, native_packed2, native_packedx);
#elif ARCH_LOONGARCH
    ff_vive_sws_rgb_bind_loong(c, native_packed1, native_packed2, native_packedx);
#endif
    c->use_mmx_vfilter = 0;
}
