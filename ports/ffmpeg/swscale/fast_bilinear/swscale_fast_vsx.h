/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_fast.h>

static void vive_vsx_line(int16_t *dst, int width, const uint8_t *src, int in, int inc, int chroma)
{
    size_t lanes = FFALIGN((size_t)width, 16);
    av_assert0(vive_sws_fast_vsx(src, (size_t)in + 16, (uint8_t *)dst, lanes * sizeof(*dst),
                                in, width, (uint32_t)inc, chroma));
}

static void hyscale_fast_vsx(SwsInternal *c, int16_t *dst, int width,
                             const uint8_t *src, int in, int inc)
{
    vive_vsx_line(dst, width, src, in, inc, 0);
}

static void hcscale_fast_vsx(SwsInternal *c, int16_t *u, int16_t *v, int width,
                             const uint8_t *src_u, const uint8_t *src_v, int in, int inc)
{
    vive_vsx_line(u, width, src_u, in, inc, 1);
    vive_vsx_line(v, width, src_v, in, inc, 1);
}
