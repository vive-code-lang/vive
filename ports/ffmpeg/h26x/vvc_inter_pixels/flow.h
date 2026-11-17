/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_pixel_plane.h>
#include <vive_vvc_inter_pixels.h>

static void FUNC(bdof_fetch_samples)(int16_t *dst, const uint8_t *src, ptrdiff_t src_pitch,
                                     int xf, int yf, int w, int h)
{
    const ptrdiff_t stride = src_pitch / (ptrdiff_t)sizeof(pixel);
    const ptrdiff_t start = ((xf >> 3) - 1) + ((yf >> 3) - 1) * stride;
    FFVivePixelPlane edge = ff_vive_pixel_plane((uint8_t *)src + start * (ptrdiff_t)sizeof(pixel),
                                               w + 2, h + 2, stride, sizeof(pixel));
    const size_t words = (h + 1) * MAX_PB_SIZE + w + 2;
    av_assert0(vive_vvc_inter_fetch((uint8_t *)(dst - MAX_PB_SIZE - 1), words * sizeof(*dst),
                                   edge.data, edge.bytes, w, h, MAX_PB_SIZE, stride, edge.origin, BIT_DEPTH, HAVE_BIGENDIAN));
}
static void FUNC(fetch_samples)(int16_t *dst, const uint8_t *src, ptrdiff_t pitch, int xf, int yf)
{
    FUNC(bdof_fetch_samples)(dst, src, pitch, xf, yf, AFFINE_MIN_BLOCK_SIZE, AFFINE_MIN_BLOCK_SIZE);
}
static void FUNC(vvci_prof)(uint8_t *dst, ptrdiff_t dst_pitch, const int16_t *src,
                            const int16_t *mx, const int16_t *my, int kind, int denom, int weight, int offset)
{
    const int w = AFFINE_MIN_BLOCK_SIZE;
    const ptrdiff_t unit = kind ? sizeof(pixel) : sizeof(int16_t);
    const ptrdiff_t stride = dst_pitch / unit;
    FFVivePixelPlane target = ff_vive_pixel_plane(dst, w, w, stride, unit);
    const size_t mv_bytes = w * w * sizeof(*mx);
    const size_t ref_bytes = ((w + 1) * MAX_PB_SIZE + w + 2) * sizeof(*src);
    uint8_t values[4 * AFFINE_MIN_BLOCK_SIZE * AFFINE_MIN_BLOCK_SIZE];
    av_assert0(vive_vvc_inter_prof(values, sizeof(values), (const uint8_t *)(src - MAX_PB_SIZE - 1), ref_bytes,
                                  (const uint8_t *)mx, mv_bytes, (const uint8_t *)my, mv_bytes,
                                  MAX_PB_SIZE + 1, MAX_PB_SIZE, w, w, BIT_DEPTH, HAVE_BIGENDIAN));
    av_assert0(vive_vvc_inter_prof_put(target.data, target.bytes, values, sizeof(values), target.origin,
                                      stride, w, w, BIT_DEPTH, HAVE_BIGENDIAN, kind,
                                      denom, (int64_t)weight, (int64_t)offset));
}
static void FUNC(apply_prof)(int16_t *dst, const int16_t *src, const int16_t *mx, const int16_t *my)
{
    FUNC(vvci_prof)((uint8_t *)dst, sizeof(*dst) * MAX_PB_SIZE, src, mx, my, 0, 0, 1, 0);
}
static void FUNC(apply_prof_uni)(uint8_t *dst, ptrdiff_t pitch, const int16_t *src,
                                 const int16_t *mx, const int16_t *my)
{
    FUNC(vvci_prof)(dst, pitch, src, mx, my, 1, 0, 1, 0);
}
static void FUNC(apply_prof_uni_w)(uint8_t *dst, ptrdiff_t pitch, const int16_t *src,
                                   const int16_t *mx, const int16_t *my, int denom, int weight, int offset)
{
    FUNC(vvci_prof)(dst, pitch, src, mx, my, 2, denom, weight, offset);
}
static void FUNC(apply_bdof)(uint8_t *dst, ptrdiff_t dst_pitch, const int16_t *p, const int16_t *q, int w, int h)
{
    const ptrdiff_t stride = dst_pitch / (ptrdiff_t)sizeof(pixel);
    FFVivePixelPlane target = ff_vive_pixel_plane(dst, w, h, stride, sizeof(pixel));
    const size_t bytes = ((h + 1) * MAX_PB_SIZE + w + 2) * sizeof(*p);
    uint8_t gradients[8 * BDOF_BLOCK_SIZE * BDOF_BLOCK_SIZE];
    av_assert0(vive_vvc_inter_bdof(target.data, target.bytes, gradients, sizeof(gradients),
                                  (const uint8_t *)(p - MAX_PB_SIZE - 1), bytes,
                                  (const uint8_t *)(q - MAX_PB_SIZE - 1), bytes,
                                  target.origin, stride, MAX_PB_SIZE + 1, MAX_PB_SIZE, w, h, BIT_DEPTH, HAVE_BIGENDIAN));
}
