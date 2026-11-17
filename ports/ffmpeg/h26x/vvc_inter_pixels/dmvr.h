/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_inter_pixels.h>
#include <h26x_pixel_plane.h>

static void FUNC(vive_dmvr)(int16_t *dst, const uint8_t *src, ptrdiff_t src_stride,
                            int h, intptr_t mx, intptr_t my, int w, int horizontal, int vertical)
{
    const ptrdiff_t stride = src_stride / (ptrdiff_t)sizeof(pixel);
    FFVivePixelPlane view = ff_vive_pixel_plane((uint8_t *)src, w + horizontal, h + vertical, stride, sizeof(pixel));
    av_assert0(vive_vvc_dmvr((uint8_t *)dst, ((h - 1) * MAX_PB_SIZE + w) * sizeof(*dst),
                             view.data, view.bytes, w, h, stride, view.origin, MAX_PB_SIZE, BIT_DEPTH,
                             HAVE_BIGENDIAN, mx, my, horizontal, vertical));
}

static void FUNC(dmvr)(int16_t *dst, const uint8_t *src, ptrdiff_t stride,
                       int h, intptr_t mx, intptr_t my, int w)
{
    FUNC(vive_dmvr)(dst, src, stride, h, 0, 0, w, 0, 0);
}

static void FUNC(dmvr_h)(int16_t *dst, const uint8_t *src, ptrdiff_t stride,
                         int h, intptr_t mx, intptr_t my, int w)
{
    FUNC(vive_dmvr)(dst, src, stride, h, mx, 0, w, 1, 0);
}

static void FUNC(dmvr_v)(int16_t *dst, const uint8_t *src, ptrdiff_t stride,
                         int h, intptr_t mx, intptr_t my, int w)
{
    FUNC(vive_dmvr)(dst, src, stride, h, 0, my, w, 0, 1);
}

static void FUNC(dmvr_hv)(int16_t *dst, const uint8_t *src, ptrdiff_t stride,
                          int h, intptr_t mx, intptr_t my, int w)
{
    FUNC(vive_dmvr)(dst, src, stride, h, mx, my, w, 1, 1);
}
