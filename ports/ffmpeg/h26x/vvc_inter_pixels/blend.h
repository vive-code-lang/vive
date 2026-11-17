/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_pixel_plane.h>
#include <vive_vvc_inter_pixels.h>

static void FUNC(vvci_combine)(uint8_t *dst, ptrdiff_t bytes_per_row, const int16_t *p, const int16_t *q,
                               int w, int h, int denom, int w0, int w1, int off,
                               const uint8_t *weights, int step_x, int step_y)
{
    const ptrdiff_t stride = bytes_per_row / (ptrdiff_t)sizeof(pixel);
    const size_t ref_bytes = ((h - 1) * MAX_PB_SIZE + w) * sizeof(*p);
    FFVivePixelPlane target = ff_vive_pixel_plane(dst, w, h, stride, sizeof(pixel));
    FFVivePixelPlane mask = { 0 };
    if (weights) {
        const ptrdiff_t last_col = (w - 1) * step_x;
        const ptrdiff_t low_col = FFMIN(last_col, 0);
        mask = ff_vive_pixel_plane((uint8_t *)weights + low_col, FFABS(last_col) + 1, h, step_y, 1);
        mask.origin -= low_col;
    }
    av_assert0(vive_vvc_inter_blend(target.data, target.bytes, (const uint8_t *)p, ref_bytes,
                                   (const uint8_t *)q, ref_bytes, mask.data, mask.bytes, target.origin,
                                   stride, mask.origin, (int64_t)step_x, (int64_t)step_y, w, h, MAX_PB_SIZE,
                                   BIT_DEPTH, HAVE_BIGENDIAN, denom, (int64_t)w0, (int64_t)w1, (int64_t)off,
                                   weights != NULL));
}
static void FUNC(avg)(uint8_t *dst, ptrdiff_t stride, const int16_t *p, const int16_t *q, int w, int h)
{
    FUNC(vvci_combine)(dst, stride, p, q, w, h, 0, 1, 1, 0, NULL, 0, 0);
}
static void FUNC(w_avg)(uint8_t *dst, ptrdiff_t stride, const int16_t *p, const int16_t *q,
                        int w, int h, int denom, int w0, int w1, int off)
{
    FUNC(vvci_combine)(dst, stride, p, q, w, h, denom, w0, w1, off, NULL, 0, 0);
}
static void FUNC(put_gpm)(uint8_t *dst, ptrdiff_t stride, int w, int h, const int16_t *p, const int16_t *q,
                          const uint8_t *weights, int step_x, int step_y)
{
    FUNC(vvci_combine)(dst, stride, p, q, w, h, 2, 0, 0, 0, weights, step_x, step_y);
}
static void FUNC(put_ciip)(uint8_t *dst, ptrdiff_t pitch, int w, int h,
                           const uint8_t *src, ptrdiff_t rpitch, int intra)
{
    const ptrdiff_t stride = pitch / (ptrdiff_t)sizeof(pixel), rstride = rpitch / (ptrdiff_t)sizeof(pixel);
    FFVivePixelPlane d = ff_vive_pixel_plane(dst, w, h, stride, sizeof(pixel));
    FFVivePixelPlane s = ff_vive_pixel_plane((uint8_t *)src, w, h, rstride, sizeof(pixel));
    av_assert0(vive_vvc_inter_ciip(d.data, d.bytes, s.data, s.bytes, d.origin, stride, s.origin, rstride,
                                  w, h, BIT_DEPTH, HAVE_BIGENDIAN, intra));
}
