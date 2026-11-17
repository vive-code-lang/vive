/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vvc_intra_pixels/plane.h>

static void FUNC(pred_planar)(uint8_t *src, const uint8_t *top, const uint8_t *left,
                              int w, int h, ptrdiff_t stride)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, w, h, stride, sizeof(pixel));
    av_assert0(vive_vvc_intra_planar(dst.data, dst.bytes, top, (w + 1) * sizeof(pixel), left, (h + 1) * sizeof(pixel),
                                    w, h, stride, dst.origin, BIT_DEPTH, HAVE_BIGENDIAN));
}
static void FUNC(pred_dc)(uint8_t *src, const uint8_t *top, const uint8_t *left,
                          int w, int h, ptrdiff_t stride)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, FFALIGN(w, 4), h, stride, sizeof(pixel));
    av_assert0(vive_vvc_intra_dc(dst.data, dst.bytes, top, w >= h ? w * sizeof(pixel) : 0,
                                left, w <= h ? h * sizeof(pixel) : 0, w, h, stride, dst.origin, BIT_DEPTH, HAVE_BIGENDIAN));
}
static void FUNC(pred_v)(uint8_t *src, const uint8_t *top, int w, int h, ptrdiff_t stride)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, w, h, stride, sizeof(pixel));
    av_assert0(vive_vvc_intra_line(dst.data, dst.bytes, top, w * sizeof(pixel), w, h, stride,
                                  dst.origin, BIT_DEPTH, HAVE_BIGENDIAN, 1));
}
static void FUNC(pred_h)(uint8_t *src, const uint8_t *left, int w, int h, ptrdiff_t stride)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, FFALIGN(w, 4), h, stride, sizeof(pixel));
    av_assert0(vive_vvc_intra_line(dst.data, dst.bytes, left, h * sizeof(pixel), w, h, stride,
                                  dst.origin, BIT_DEPTH, HAVE_BIGENDIAN, 0));
}
static void FUNC(pred_mip)(uint8_t *src, const uint8_t *top, const uint8_t *left,
                           int w, int h, ptrdiff_t stride, int mode_id, int transposed)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, w, h, stride, sizeof(pixel));
    uint8_t reduced[8 * sizeof(uint64_t)];
    uint64_t size_id, bytes;
    av_assert0(vive_vvc_intra_mip_source(w, h, &size_id, &bytes));
    const uint8_t *weights = ff_vvc_get_mip_matrix(size_id, mode_id);
    av_assert0(vive_vvc_intra_mip(dst.data, dst.bytes, reduced, sizeof(reduced), top, w * sizeof(pixel),
                                 left, h * sizeof(pixel), weights, bytes, w, h, stride, dst.origin,
                                 BIT_DEPTH, HAVE_BIGENDIAN, size_id, !!transposed));
}
static void FUNC(pred_angular_v)(uint8_t *src, const uint8_t *top, const uint8_t *left,
                                 int w, int h, ptrdiff_t stride, int c_idx, int mode,
                                 int ref, int filter, int pdpc)
{
    vvi_angle(src, top, left, w, h, stride, c_idx, mode, ref, filter, pdpc, BIT_DEPTH, sizeof(pixel), 1);
}
static void FUNC(pred_angular_h)(uint8_t *src, const uint8_t *top, const uint8_t *left,
                                 int w, int h, ptrdiff_t stride, int c_idx, int mode,
                                 int ref, int filter, int pdpc)
{
    vvi_angle(src, left, top, w, h, stride, c_idx, mode, ref, filter, pdpc, BIT_DEPTH, sizeof(pixel), 0);
}
